"""Review a failed pure wheel against an independently retained rebuild.

A member-equivalent rebuild is functional recovery, never the old wheel or an
acceptance receipt. The rebuilt wheel and recipe remain required at execution.
"""

from __future__ import annotations

import base64
import csv
import fcntl
import hashlib
import io
import json
import os
import re
import stat
import subprocess
import tomllib
import zipfile
from dataclasses import asdict
from email.parser import BytesParser
from pathlib import Path, PurePosixPath

from devtools.maintenance.artifact_retention import (
    external_destination,
    file_record,
    maintained_references,
    reserve_completion,
    write_completion,
)
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)

_RUN = re.compile(r"[0-9]{8}T[0-9]{6}Z-[0-9a-f]{32}\Z")
_HASH = re.compile(r"[0-9a-f]{64}\Z")


def _external_file(repository: Path, path: Path) -> Path:
    resolved = path.absolute()
    if resolved.resolve(strict=True) != resolved or resolved.is_relative_to(repository):
        raise ValueError("recovery input must be an unlinked external file")
    info = resolved.stat()
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise ValueError("recovery input must be a single-link regular file")
    return resolved


def wheel_members(path: Path) -> tuple[str, int]:
    """Check RECORD and bind member paths, content, file types and execute bits."""
    records: dict[str, tuple[int, str, int, int]] = {}
    record_name: str | None = None
    record_data: bytes | None = None
    total = 0
    try:
        with zipfile.ZipFile(path) as archive:
            for info in archive.infolist():
                name = info.filename
                parts = PurePosixPath(name).parts
                mode = info.external_attr >> 16
                kind = stat.S_IFMT(mode)
                if (
                    not name
                    or "\\" in name
                    or name.startswith("/")
                    or any(part in ("", ".", "..") for part in name.split("/"))
                    or not parts
                    or name != str(PurePosixPath(name))
                    or name in records
                    or info.create_system != 3
                    or kind != stat.S_IFREG
                    or info.is_dir()
                    or info.file_size > 64 * 1024 * 1024
                ):
                    raise ValueError("unsafe or duplicate wheel member")
                total += info.file_size
                if len(records) >= 100_000 or total > 512 * 1024 * 1024:
                    raise ValueError("wheel member limit exceeded")
                data = archive.read(info)
                if len(data) != info.file_size:
                    raise ValueError("invalid wheel member length")
                records[name] = (
                    info.file_size,
                    hashlib.sha256(data).hexdigest(),
                    kind,
                    mode & 0o111,
                )
                if name.count("/") == 1 and name.endswith(".dist-info/RECORD"):
                    if record_name is not None or len(data) > 8 * 1024 * 1024:
                        raise ValueError("ambiguous or oversized wheel RECORD")
                    record_name, record_data = name, data
    except (zipfile.BadZipFile, RuntimeError, OSError) as error:
        raise ValueError("unreadable recovery wheel") from error
    if record_name is None or record_data is None:
        raise ValueError("wheel RECORD is missing")
    seen: set[str] = set()
    try:
        text = record_data.decode("utf-8")
        for row in csv.reader(io.StringIO(text, newline=""), strict=True):
            if len(row) != 3:
                raise ValueError("wheel RECORD row is malformed")
            name, recorded_hash, recorded_size = row
            if name in seen or name not in records:
                raise ValueError("wheel RECORD has duplicate or unexpected paths")
            seen.add(name)
            size, digest, _, _ = records[name]
            if name == record_name:
                if recorded_hash or recorded_size:
                    raise ValueError("wheel RECORD self row must be empty")
            else:
                expected = (
                    base64.urlsafe_b64encode(bytes.fromhex(digest))
                    .rstrip(b"=")
                    .decode("ascii")
                )
                if recorded_hash != "sha256=" + expected or recorded_size != str(size):
                    raise ValueError("wheel RECORD digest or size differs")
    except (UnicodeDecodeError, csv.Error) as error:
        raise ValueError("wheel RECORD is unreadable") from error
    if seen != set(records):
        raise ValueError("wheel RECORD omits archive members")
    encoded = json.dumps(
        sorted((name, *value) for name, value in records.items()),
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode()
    return hashlib.sha256(encoded).hexdigest(), len(records)


def _pinned_build_versions(build: object, tools: object) -> dict[str, str]:
    """Use only exact requirements pinned by source and its recorded toolchain."""
    config = string_keyed_mapping(build)
    versions = string_keyed_mapping(tools)
    if (
        config is None
        or versions is None
        or config.get("build-backend") != "setuptools.build_meta"
    ):
        raise ValueError("source build backend is not pinned")
    requirements = config.get("requires")
    if not is_object_list_instance(requirements) or not requirements:
        raise ValueError("source build requirements are missing")
    result: dict[str, str] = {}
    for requirement in requirements:
        if type(requirement) is not str:
            raise ValueError("source build requirement is not exact")
        match = re.fullmatch(
            r"([A-Za-z0-9][A-Za-z0-9_.-]*)==([A-Za-z0-9][A-Za-z0-9.+_-]*)", requirement
        )
        if match is None:
            raise ValueError("source build requirement is not exact")
        name = re.sub(r"[-_.]+", "-", match.group(1)).lower()
        version = match.group(2)
        if name in result or versions.get(name) != version:
            raise ValueError("build requirement differs from historical tools")
        result[name] = version
    pip_version = versions.get("pip")
    if type(pip_version) is not str or not re.fullmatch(
        r"[A-Za-z0-9][A-Za-z0-9.+_-]*", pip_version
    ):
        raise ValueError("historical pip version is missing")
    if "pip" in result and result["pip"] != pip_version:
        raise ValueError("pip version is inconsistent")
    result["pip"] = pip_version
    return result


def _dependency_identity(path: Path) -> tuple[str, str]:
    """Identify the supplied actual wheel from its unique METADATA member."""
    try:
        with zipfile.ZipFile(path) as archive:
            metadata = [
                entry
                for entry in archive.infolist()
                if entry.filename.count("/") == 1
                and entry.filename.endswith(".dist-info/METADATA")
            ]
            if len(metadata) != 1 or metadata[0].file_size > 1024 * 1024:
                raise ValueError("dependency wheel metadata is missing or ambiguous")
            message = BytesParser().parsebytes(
                archive.read(metadata[0]), headersonly=True
            )
    except (zipfile.BadZipFile, OSError, RuntimeError) as error:
        raise ValueError("dependency artifact is not a readable wheel") from error
    names, versions = message.get_all("Name", []), message.get_all("Version", [])
    if len(names) != 1 or len(versions) != 1:
        raise ValueError("dependency wheel identity is incomplete")
    name, version = names[0], versions[0]
    if type(name) is not str or type(version) is not str:
        raise ValueError("dependency wheel identity is incomplete")
    return re.sub(r"[-_.]+", "-", name).lower(), version


def _recipe(
    repository: Path,
    report: dict[str, object],
    required: dict[str, str],
    original_name: str,
) -> dict[str, object]:
    """Bind real inputs and smoke output to the recorded offline recipe."""
    from devtools.maintenance import installed_payload_retirement as owner

    dependencies = string_keyed_mapping(report.get("dependencies"))
    artifacts = string_keyed_mapping(report.get("dependency_artifacts"))
    commands = report.get("commands")
    expected = {f"{name}-{version}" for name, version in required.items()}
    if (
        dependencies is None
        or artifacts is None
        or set(dependencies) != expected
        or set(artifacts) != expected
        or not is_object_list_instance(commands)
        or len(commands) < 5
        or report.get("acceptance") is not False
        or report.get("retired") is not False
    ):
        raise ValueError("functional recovery recipe is invalid")
    verified: dict[str, dict[str, str]] = {}
    for name, version in required.items():
        key = f"{name}-{version}"
        digest, path_name = dependencies[key], artifacts[key]
        if (
            type(digest) is not str
            or not _HASH.fullmatch(digest)
            or type(path_name) is not str
        ):
            raise ValueError("functional recovery dependency is invalid")
        path = _external_file(repository, Path(path_name))
        if owner.regular_file_sha256(path) != digest or _dependency_identity(path) != (
            name,
            version,
        ):
            raise ValueError("functional recovery dependency artifact differs")
        verified[key] = {"path": str(path), "sha256": digest}
    rows = [string_keyed_mapping(row) for row in commands]
    if any(row is None for row in rows):
        raise ValueError("functional recovery commands are invalid")
    argv_rows: list[list[str]] = []
    for row in rows:
        assert row is not None
        args, digest = row.get("argv"), row.get("stdout_sha256")
        if (
            not is_object_list_instance(args)
            or not args
            or not all(type(a) is str for a in args)
            or type(row.get("result")) is not int
            or row.get("result") != 0
            or type(digest) is not str
            or not _HASH.fullmatch(digest)
        ):
            raise ValueError("functional recovery command did not complete")
        argv_rows.append([str(arg) for arg in args])
    venv_rows = [
        row for row in argv_rows if len(row) >= 5 and row[1:4] == ["-I", "-m", "venv"]
    ]
    if len(venv_rows) != 1:
        raise ValueError("functional recovery venv command is missing")
    python = _external_file(repository, Path(venv_rows[0][0]))
    python_digest = owner.regular_file_sha256(python)
    if report.get("python_sha256") != python_digest:
        raise ValueError("functional recovery Python artifact differs")
    venv = Path(venv_rows[0][4])
    venv_python = str(venv / "bin" / "python")
    installs = [
        row
        for row in argv_rows
        if len(row) >= 7
        and row[0] == venv_python
        and row[1:5] == ["-I", "-m", "pip", "install"]
    ]
    builds = [
        row
        for row in argv_rows
        if len(row) >= 7
        and row[0] == venv_python
        and row[1:5] == ["-I", "-m", "pip", "wheel"]
    ]
    if len(installs) != 2 or len(builds) != 1:
        raise ValueError("functional recovery pip commands are incomplete")
    build_row = builds[0]
    if (
        any(
            "--no-index" not in row or "--no-deps" not in row
            for row in (*installs, build_row)
        )
        or "--no-build-isolation" not in build_row
    ):
        raise ValueError("functional recovery build is not offline and bounded")
    dependency_names = {
        f"{name.replace('-', '_')}-{version}-py3-none-any.whl"
        for name, version in required.items()
    }
    install_names = [
        {Path(item).name for item in row if item.endswith(".whl")} for row in installs
    ]
    if not any(names == dependency_names for names in install_names):
        raise ValueError("functional recovery dependency install differs")
    output_positions = [
        index for index, value in enumerate(build_row) if value in ("-w", "--wheel-dir")
    ]
    if len(output_positions) != 1 or output_positions[0] + 1 >= len(build_row):
        raise ValueError("functional recovery output directory is missing")
    output = Path(build_row[output_positions[0] + 1])
    if not any(
        any(
            Path(item).name == original_name and Path(item).parent == output
            for item in row
        )
        for row in installs
    ):
        raise ValueError("functional recovery wheel install is missing")
    smoke_rows = [
        (row, command)
        for row, command in zip(argv_rows, rows, strict=True)
        if row[0] == str(venv / "bin" / "number-compiler")
    ]
    if len(smoke_rows) != 1:
        raise ValueError("functional recovery smoke command is missing")
    smoke_argv, smoke_record = smoke_rows[0]
    smoke_path_name = report.get("smoke_stdout")
    if type(smoke_path_name) is not str or smoke_record is None:
        raise ValueError("functional recovery smoke output is missing")
    smoke_path = _external_file(repository, Path(smoke_path_name))
    if smoke_path.stat().st_size > 1024 * 1024:
        raise ValueError("functional recovery smoke output is oversized")
    smoke_bytes = smoke_path.read_bytes()
    if hashlib.sha256(smoke_bytes).hexdigest() != smoke_record.get("stdout_sha256"):
        raise ValueError("functional recovery smoke output digest differs")
    try:
        smoke: object = json.loads(smoke_bytes)
    except (ValueError, UnicodeDecodeError):
        try:
            smoke = smoke_bytes.decode("utf-8")
        except UnicodeDecodeError as error:
            raise ValueError("functional recovery smoke output is invalid") from error
    try:
        smoke_matches = json.dumps(
            smoke, sort_keys=True, allow_nan=False
        ) == json.dumps(report.get("smoke"), sort_keys=True, allow_nan=False)
    except (TypeError, ValueError) as error:
        raise ValueError("functional recovery smoke result is invalid") from error
    smoke_data = string_keyed_mapping(smoke)
    if (
        "smoke" not in report
        or not smoke_matches
        or len(smoke_argv) < 2
        or (
            smoke_data is not None
            and "family" in smoke_data
            and smoke_data["family"] != smoke_argv[1]
        )
    ):
        raise ValueError("functional recovery smoke result differs")
    return {
        "dependencies": verified,
        "python": str(python),
        "python_sha256": python_digest,
        "smoke_stdout": str(smoke_path),
        "smoke_sha256": hashlib.sha256(smoke_bytes).hexdigest(),
    }


def _refuse_reusable_receipts(run: Path) -> None:
    """Fail closed if any receipt inside the failed run remains reusable."""

    def failed(error: OSError) -> None:
        raise error

    for directory, _dirs, names in os.walk(run, followlinks=False, onerror=failed):
        for name in names:
            path = Path(directory) / name
            if path.suffix not in (".json", ".jsonl"):
                continue
            if path.stat().st_size > 64 * 1024 * 1024:
                raise ValueError("oversized in-run receipt")
            data = path.read_bytes()
            if not any(
                key in data
                for key in (b'"reusable"', b'"cacheable"', b'"acceptance_verified"')
            ):
                continue
            documents = data.splitlines() if path.suffix == ".jsonl" else [data]
            for raw in documents:
                try:
                    value: object = json.loads(raw)
                except ValueError as error:
                    raise ValueError("unreadable in-run reuse receipt") from error
                pending: list[object] = [value]
                while pending:
                    item = pending.pop()
                    if (row := string_keyed_mapping(item)) is not None:
                        for key in ("reusable", "cacheable", "acceptance_verified"):
                            if key in row and type(row[key]) is not bool:
                                raise ValueError("an in-run reuse status is malformed")
                            if row.get(key) is True:
                                raise ValueError(
                                    "a reusable receipt still references this run"
                                )
                        pending.extend(row.values())
                    elif is_object_list_instance(item):
                        pending.extend(item)


def snapshot(
    repository: Path,
    target: Path,
    recovery: Path,
    rebuilt: Path,
    prior_review: Path,
    prior_completion: Path,
    *,
    lease_fd: int | None = None,
) -> dict[str, object]:
    """Recheck one failed historical pure wheel and its recovery evidence."""
    from devtools.maintenance import installed_payload_retirement as owner

    repository = repository.resolve(strict=True)
    results = repository / "results"
    target = target.absolute()
    if results.is_symlink() or not results.is_dir():
        raise ValueError("results must be a real directory")
    try:
        relative = target.relative_to(results)
    except ValueError as error:
        raise ValueError("wheel is outside results") from error
    parts = relative.parts
    if (
        len(parts) != 6
        or parts[0] != "runs"
        or not _RUN.fullmatch(parts[1])
        or parts[2:5] != ("package-pure", "checks", "package_release")
        or not parts[5].endswith("-py3-none-any.whl")
        or target.resolve(strict=True) != target
        or target.stat().st_nlink != 1
    ):
        raise ValueError("wheel is not a known historical pure artifact")
    if (
        subprocess.run(
            ["git", "check-ignore", "-q", "results/"], cwd=repository, check=False
        ).returncode
        != 0
    ):
        raise ValueError("results are not ignored")
    if subprocess.check_output(["git", "ls-files", "--", "results"], cwd=repository):
        raise ValueError("tracked results require manual retention")
    run = results / "runs" / parts[1]
    run_rel = "runs/" + run.name
    _refuse_reusable_receipts(run)
    if run_rel in maintained_references(repository):
        raise ValueError("maintained source references this run")
    if any(
        not p
        or p == run_rel
        or p.startswith(run_rel + "/")
        or run_rel.startswith(p + "/")
        for p in owner.inspect_paths_in_use(
            results, held_directory=None if lease_fd is None else (lease_fd, run)
        )
    ):
        raise ValueError("a live process references this run")
    manifest_path = run / "manifest.json"
    manifest = owner.read_receipt(manifest_path)
    source = string_keyed_mapping(manifest.get("git_source_before"))
    if (
        manifest.get("outcome") != "failed"
        or manifest.get("reusable") is not False
        or manifest.get("cacheable") is not False
        or manifest.get("acceptance_verified") is not False
        or manifest.get("git_identity_unchanged") is not True
        or manifest.get("evidence_mode") not in ("acceptance", "development")
        or type(manifest.get("source_root")) is not str
        or not Path(str(manifest["source_root"])).is_absolute()
        or type(manifest.get("command")) is not list
        or type(manifest.get("tool_versions")) is not dict
        or type(manifest.get("limits")) is not dict
        or type(manifest.get("finished_at")) is not str
        or source is None
        or source != manifest.get("git_source_after")
        or source.get("git_dirty") is not False
    ):
        raise ValueError("run lacks a nonreusable failed receipt")
    commit, tree = source.get("git_commit"), source.get("git_tree")
    if (
        type(commit) is not str
        or not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit)
        or type(tree) is not str
    ):
        raise ValueError("run source identity is incomplete")
    current = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    actual_tree = subprocess.check_output(
        ["git", "rev-parse", "--verify", commit + "^{tree}"], cwd=repository, text=True
    ).strip()
    if commit == current or tree != actual_tree:
        raise ValueError("current source or changed source tree")
    locks = subprocess.check_output(
        ["git", "ls-tree", "-r", commit, "--", "pyproject.toml", "uv.lock"],
        cwd=repository,
        text=True,
    )
    if "pyproject.toml" not in locks:
        raise ValueError("source lock identity is unavailable")
    pyproject = subprocess.check_output(
        ["git", "show", commit + ":pyproject.toml"], cwd=repository, text=True
    )
    project = tomllib.loads(pyproject)
    build = string_keyed_mapping(project.get("build-system"))
    required = _pinned_build_versions(build, manifest.get("tool_versions"))
    verification_path = target.parent / "verification.json"
    verification = owner.read_receipt(verification_path)
    original_sha = owner.regular_file_sha256(target)
    if (
        verification.get("wheel") != target.name
        or verification.get("wheel_sha256") != original_sha
    ):
        raise ValueError("original wheel differs from its receipt")
    package_receipt = owner.read_receipt(run / "package-pure.json")
    if (
        package_receipt.get("outcome") != "completed"
        or package_receipt.get("child_returncode") != 0
        or package_receipt.get("cleanup_confirmed") is not True
    ):
        raise ValueError("pure package command receipt is incomplete")
    prior_review = _external_file(repository, prior_review)
    prior_completion = _external_file(repository, prior_completion)
    review = owner.read_receipt(prior_review)
    completion = owner.read_receipt(prior_completion)
    old_target = review.get("target")
    if (
        review.get("kind") != "historical-installed-package-retirement"
        or completion.get("kind") != "historical-retirement-complete"
        or type(old_target) is not str
        or not old_target.startswith(
            run_rel + "/package-pure/checks/package_release/installed/environment/"
        )
        or ".." in Path(old_target).parts
        or review.get("source") != source
        or review.get("wheel_sha256") != original_sha
        or review.get("wheel") != relative.as_posix()
        or review.get("installed_path")
        != str(repository / "results" / old_target / "__init__.py")
        or review.get("valid_acceptance") is not False
        or completion.get("review_sha256") != owner.regular_file_sha256(prior_review)
        or completion.get("target") != old_target
        or completion.get("valid_acceptance") is not False
        or (repository / "results" / old_target).exists()
    ):
        raise ValueError("prior installed retirement is not complete")
    recovery = _external_file(repository, recovery)
    rebuilt = _external_file(repository, rebuilt)
    report = owner.read_receipt(recovery)
    recipe_inputs = _recipe(repository, report, required, target.name)
    rebuilt_sha = owner.regular_file_sha256(rebuilt)
    if (
        report.get("source") != commit
        or report.get("tree") != tree
        or report.get("historical_manifest") != owner.regular_file_sha256(manifest_path)
        or report.get("original_sha256") != original_sha
        or report.get("rebuilt_sha256") != rebuilt_sha
        or report.get("byte_identical") is not (original_sha == rebuilt_sha)
        or report.get("differing_members") != []
    ):
        raise ValueError("functional recovery report does not bind these artifacts")
    old_digest, old_count = wheel_members(target)
    new_digest, new_count = wheel_members(rebuilt)
    if (
        old_digest != new_digest
        or old_count != new_count
        or type(report.get("members")) is not int
        or report.get("members") != old_count
    ):
        raise ValueError("recovered wheel member contents differ")
    deps = owner.receipt_dependencies(results, run, target, content_digest=original_sha)
    return {
        "schema": 1,
        "kind": "historical-functional-wheel-retirement",
        "valid_acceptance": False,
        "repository": str(repository),
        "current_commit": current,
        "target": relative.as_posix(),
        "source": dict(source),
        "source_pin": "refs/retention/source/" + commit,
        "source_locks": locks,
        "manifest_sha256": owner.regular_file_sha256(manifest_path),
        "verification_sha256": owner.regular_file_sha256(verification_path),
        "package_receipt_sha256": owner.regular_file_sha256(run / "package-pure.json"),
        "original_sha256": original_sha,
        "original_record": asdict(file_record(results, target)),
        "recovery": str(recovery),
        "recovery_sha256": owner.regular_file_sha256(recovery),
        "rebuilt": str(rebuilt),
        "rebuilt_sha256": rebuilt_sha,
        "member_digest": old_digest,
        "member_count": old_count,
        "exact_archive_equal": original_sha == rebuilt_sha,
        "prior_review": str(prior_review),
        "prior_review_sha256": owner.regular_file_sha256(prior_review),
        "prior_completion": str(prior_completion),
        "prior_completion_sha256": owner.regular_file_sha256(prior_completion),
        "dependencies": deps,
        "recipe_inputs": recipe_inputs,
        "recipe_authority": "reported; artifacts and wheel members independently checked",
    }


def plan(
    repository: Path,
    target: Path,
    receipt: Path,
    *,
    recovery: Path,
    rebuilt: Path,
    prior_review: Path,
    prior_completion: Path,
) -> dict[str, object]:
    from devtools.maintenance import installed_payload_retirement as owner

    value = snapshot(
        repository, target, recovery, rebuilt, prior_review, prior_completion
    )
    owner.write_review(repository, receipt, value)
    return value


def apply(
    repository: Path,
    receipt: Path,
    completion: Path,
    *,
    acknowledge_external: bool = False,
) -> dict[str, object]:
    """Revalidate the reviewed wheel and its retained recovery before unlink."""
    from devtools.maintenance import installed_payload_retirement as owner

    if type(acknowledge_external) is not bool:
        raise TypeError("external reconciliation acknowledgement must be bool")
    repository = repository.resolve(strict=True)
    receipt = _external_file(repository, receipt)
    reviewed = owner.read_receipt(receipt)
    review_sha = owner.regular_file_sha256(receipt)
    if (
        reviewed.get("kind") != "historical-functional-wheel-retirement"
        or reviewed.get("valid_acceptance") is not False
    ):
        raise ValueError("invalid functional wheel review")
    fields = tuple(
        reviewed.get(name)
        for name in (
            "target",
            "recovery",
            "rebuilt",
            "prior_review",
            "prior_completion",
        )
    )
    if not all(type(value) is str for value in fields):
        raise ValueError("functional wheel review paths are malformed")
    target_name, recovery_name, rebuilt_name, prior_name, completed_name = fields
    assert (
        isinstance(target_name, str)
        and isinstance(recovery_name, str)
        and isinstance(rebuilt_name, str)
    )
    assert isinstance(prior_name, str) and isinstance(completed_name, str)
    relative = Path(target_name)
    if (
        relative.is_absolute()
        or ".." in relative.parts
        or len(relative.parts) < 2
        or relative.parts[0] != "runs"
        or not _RUN.fullmatch(relative.parts[1])
    ):
        raise ValueError("invalid reviewed wheel path")
    target = repository / "results" / relative
    run = repository / "results" / "runs" / relative.parts[1]
    fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        observed = snapshot(
            repository,
            target,
            Path(recovery_name),
            Path(rebuilt_name),
            Path(prior_name),
            Path(completed_name),
            lease_fd=fd,
        )
        if observed != reviewed:
            raise ValueError("functional wheel review is stale")
        dependencies = reviewed.get("dependencies")
        if not is_object_list_instance(dependencies) or type(dependencies) is not list:
            raise ValueError("reviewed dependency inventory is invalid")
        if not acknowledge_external and any(
            (row := string_keyed_mapping(item)) is not None
            and row.get("relation") == "unscanned_external_directory"
            for item in dependencies
        ):
            raise ValueError(
                "external directories require explicit reconciliation acknowledgement"
            )
        destination = external_destination(repository, completion)
        source = string_keyed_mapping(reviewed.get("source"))
        if source is None or type(source.get("git_commit")) is not str:
            raise ValueError("source pin is missing")
        commit = str(source["git_commit"])
        pin = "refs/retention/source/" + commit
        if reviewed.get("source_pin") != pin:
            raise ValueError("source pin differs")
        actual = subprocess.check_output(
            ["git", "rev-parse", "--verify", pin + "^{commit}"],
            cwd=repository,
            text=True,
        ).strip()
        if actual != commit:
            raise ValueError("source pin is unavailable")
        if (
            run.stat().st_ino != os.fstat(fd).st_ino
            or owner.regular_file_sha256(receipt) != review_sha
        ):
            raise ValueError("run or review changed")
        run_rel = "runs/" + run.name
        if any(
            not path
            or path == run_rel
            or path.startswith(run_rel + "/")
            or run_rel.startswith(path + "/")
            for path in owner.inspect_paths_in_use(
                repository / "results", held_directory=(fd, run)
            )
        ):
            raise ValueError("a process still references this run")
        # Recheck the retained recovery and target immediately before unlink.
        if owner.regular_file_sha256(Path(rebuilt_name)) != reviewed.get(
            "rebuilt_sha256"
        ) or owner.regular_file_sha256(Path(recovery_name)) != reviewed.get(
            "recovery_sha256"
        ):
            raise ValueError("retained recovery changed")
        if asdict(file_record(repository / "results", target)) != reviewed.get(
            "original_record"
        ):
            raise ValueError("original wheel changed")
        descriptor = reserve_completion(destination)
        try:
            target.unlink()
            result: dict[str, object] = {
                "schema": 1,
                "kind": "historical-functional-wheel-retirement-complete",
                "valid_acceptance": False,
                "exact_archive_equal": reviewed["exact_archive_equal"],
                "review_sha256": review_sha,
                "target": target_name,
                "external_reconciliation_acknowledged": acknowledge_external,
            }
            write_completion(descriptor, result)
        finally:
            os.close(descriptor)
        return result
    finally:
        os.close(fd)


# Shared provenance checks for post-replay retirement.
external_recovery_file = _external_file
historical_run_pattern = _RUN
pinned_build_versions = _pinned_build_versions
checked_recovery_recipe = _recipe
refuse_reusable_receipts = _refuse_reusable_receipts
