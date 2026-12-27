"""Review failed historical installed copies and recovered pure wheels.

A compact external record describes a retirement, never a valid acceptance.
Functional wheel recovery retains the separately rebuilt wheel and provenance.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import stat
import subprocess
import zipfile
from dataclasses import asdict
from pathlib import Path

from devtools.checks.run_retention import bytecode_candidates
from devtools.maintenance.artifact_retention import (
    external_destination,
    file_record,
    inventory_files,
    maintained_references,
    reserve_completion,
    write_completion,
)
from devtools.maintenance.process_usage import paths_in_use
from devtools.maintenance.retained_timing_source import retained_timing_reference
from devtools.paths import repository_root
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)

_RUN = re.compile(r"[0-9]{8}T[0-9]{6}Z-[0-9a-f]{32}\Z")
_RECEIPT_SUFFIXES = frozenset({".json", ".jsonl", ".log", ".txt", ".xml"})


def regular_file_sha256(path: Path) -> str:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or linked required original: {path}")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_receipt(path: Path) -> dict[str, object]:
    regular_file_sha256(path)
    data: object = json.loads(path.read_text(encoding="utf-8"))
    mapping = string_keyed_mapping(data)
    if type(data) is not dict or mapping is None:
        raise ValueError(f"invalid required receipt: {path}")
    return dict(mapping)


def _receipt_dependencies(
    results: Path,
    run: Path,
    target: Path,
    *,
    content_digest: str | None = None,
    owned_marker: Path | None = None,
) -> list[dict[str, object]]:
    """Bind receipt content and retain exact information about external links."""
    if owned_marker is not None and owned_marker != target.with_name(
        target.name + ".json"
    ):
        raise ValueError("owned marker does not name the selected scratch tree")
    found: list[dict[str, object]] = []
    run_name = run.name.encode()
    target_name = os.fsencode(target)
    seen: set[tuple[int, int]] = set()

    def failed(error: OSError) -> None:
        raise error

    def inspect_link(path: Path) -> bool:
        text = os.readlink(path)
        lexical = Path(os.path.abspath(path.parent / text))
        # A venv may link bin/python3 to its own validated interpreter link.
        # Outside aliases and resolved destinations still require rejection.
        if not path.is_relative_to(target) and (
            lexical == target
            or lexical.is_relative_to(target)
            or target.is_relative_to(lexical)
        ):
            raise ValueError(f"another alias references this run: {path}")
        try:
            destination = path.resolve(strict=True)
        except FileNotFoundError:
            if path.is_relative_to(run) or lexical.is_relative_to(run):
                raise ValueError(f"candidate run has a dangling link: {path}") from None
            unresolved = path.resolve(strict=False)
            if (
                unresolved == target
                or unresolved.is_relative_to(target)
                or target.is_relative_to(unresolved)
                or unresolved.is_relative_to(run)
            ):
                raise ValueError(
                    f"another alias references the target: {path}"
                ) from None
            found.append(
                {
                    "path": path.relative_to(results).as_posix(),
                    "relation": "unavailable_symlink",
                    "link_text": text,
                    "lstat": asdict(file_record(results, path)),
                }
            )
            return False
        if (
            destination == target
            or destination.is_relative_to(target)
            or target.is_relative_to(destination)
        ):
            raise ValueError(f"another alias references this run: {path}")
        found.append(
            {
                "path": path.relative_to(results).as_posix(),
                "relation": "bound_symlink",
                "link_text": text,
                "lstat": asdict(file_record(results, path)),
            }
        )
        return True

    def timing_reference(path: Path, content: bytes) -> bool:
        if target_name in content:
            return False
        source = string_keyed_mapping(
            read_receipt(run / "manifest.json").get("git_source_before")
        )
        if source is None or not retained_timing_reference(
            path, content, run, results.parent, source.get("git_commit")
        ):
            return False
        paths = {
            *run.glob("*.json"),
            *run.glob("*.phases.jsonl"),
            *run.glob("*-workers/*/*.phases.jsonl"),
            *run.glob("bounded/*-attempt/all.phases.jsonl"),
        }
        for input_path in sorted(paths):
            if input_path.resolve(strict=True) != input_path:
                raise ValueError("timing input is linked")
            found.append(
                {
                    "path": input_path.relative_to(results).as_posix(),
                    "sha256": regular_file_sha256(input_path),
                    "relation": "retained_timing_input",
                }
            )
            if input_path.parent == run and input_path.suffix == ".json":
                report = read_receipt(input_path)
                markers = report.get("worker_active_paths", [])
                if not is_object_list_instance(markers) or type(markers) is not list:
                    raise ValueError("timing marker list is malformed")
                for marker_name in markers:
                    if type(marker_name) is not str:
                        raise ValueError("timing marker path is malformed")
                    marker = Path(marker_name)
                    if marker.is_relative_to(run):
                        if (
                            marker.is_relative_to(target)
                            or marker.resolve(strict=True) != marker
                        ):
                            raise ValueError("timing marker depends on retired payload")
                        found.append(
                            {
                                "path": marker.relative_to(results).as_posix(),
                                "sha256": regular_file_sha256(marker),
                                "relation": "retained_timing_marker",
                            }
                        )
        return True

    def child_failure_corroborated() -> bool:
        manifest = read_receipt(run / "manifest.json")
        steps = manifest.get("steps")
        if (
            manifest.get("outcome") != "failed"
            or manifest.get("reusable") is not False
            or manifest.get("cacheable") is not False
            or manifest.get("acceptance_verified") is not False
            or not is_object_list_instance(steps)
            or type(steps) is not list
        ):
            return False
        return any(
            row.get("name") == "all"
            and row.get("outcome") == "child_failed"
            and row.get("process_outcome") == "child_failed"
            and type(row.get("child_returncode")) is int
            and row["child_returncode"] != 0
            and row.get("cleanup_confirmed") is True
            for item in steps
            if (row := string_keyed_mapping(item)) is not None
        )

    for directory, dirs, files in os.walk(results, followlinks=False, onerror=failed):
        parent = Path(directory)
        info = parent.stat()
        identity = info.st_dev, info.st_ino
        if identity in seen:
            dirs.clear()
            continue
        seen.add(identity)
        for name in tuple(dirs):
            child = parent / name
            if child.is_symlink():
                if not inspect_link(child):
                    dirs.remove(name)
                elif not child.resolve(strict=True).is_relative_to(results):
                    dirs.remove(name)
                    found.append(
                        {
                            "path": child.relative_to(results).as_posix(),
                            "relation": "unscanned_external_directory",
                            "link_text": os.readlink(child),
                            "lstat": asdict(file_record(results, child)),
                        }
                    )
        for name in files:
            path = parent / name
            if path == owned_marker:
                continue
            linked = path.is_symlink()
            if linked and not inspect_link(path):
                continue
            if path.suffix not in _RECEIPT_SUFFIXES or path.is_relative_to(target):
                continue
            if not path.is_file():
                raise ValueError(f"unverifiable receipt: {path}")
            if path.stat().st_size > 64 * 1024 * 1024:
                raise ValueError(f"oversized receipt: {path}")
            content = path.read_bytes()
            if (
                content_digest is not None
                and content_digest.encode("ascii") in content
                and not path.is_relative_to(run)
            ):
                raise ValueError(
                    f"another receipt references this wheel digest: {path}"
                )
            if run_name not in content and target_name not in content:
                if linked:
                    found.append(
                        {
                            "path": path.relative_to(results).as_posix(),
                            "sha256": hashlib.sha256(content).hexdigest(),
                            "relation": "linked_receipt_content",
                        }
                    )
                continue
            relation = "within_run"
            if not path.is_relative_to(run):
                lines = content.splitlines()
                if timing_reference(path, content):
                    relation = "timing_source_run_directory"
                elif (
                    path.suffix == ".log"
                    and len(lines) >= 2
                    and (
                        lines[-2] in (b"all: timeout", b"all: measurement_failed")
                        or (
                            lines[-2] == b"all: child_failed"
                            and child_failure_corroborated()
                        )
                    )
                    and lines[-1] == os.fsencode(run)
                    and content.count(run_name) == 1
                    and target_name not in content
                ):
                    relation = "terminal_failure_run_directory"
                else:
                    raise ValueError(f"another receipt references this run: {path}")
            found.append(
                {
                    "path": path.relative_to(results).as_posix(),
                    "sha256": hashlib.sha256(content).hexdigest(),
                    "relation": relation,
                }
            )
    bound_links = sorted(
        (item for item in found if item["relation"] == "bound_symlink"),
        key=lambda item: str(item["path"]),
    )
    if len(bound_links) > 128:
        found = [item for item in found if item["relation"] != "bound_symlink"]
        found.append(
            {
                "path": "<bound-symlink-inventory>",
                "relation": "bound_symlink_inventory",
                "count": len(bound_links),
                "sha256": hashlib.sha256(
                    json.dumps(
                        bound_links, sort_keys=True, separators=(",", ":")
                    ).encode()
                ).hexdigest(),
            }
        )
    return sorted(found, key=lambda item: (str(item["path"]), str(item["relation"])))


def wheel_tree_records(
    results: Path, target: Path, wheel: Path, *, package: str = "number_compiler"
) -> tuple[list[dict[str, object]], int]:
    """Match every retained original to the verified wheel or source-backed pyc."""
    records = inventory_files(results, target)
    package_files: dict[str, Path] = {}
    bytecodes: list[Path] = []
    directories: set[Path] = set()
    for record in records:
        path = results / record.path
        if record.kind == "directory":
            directories.add(path)
            continue
        if record.kind != "file" or path.stat().st_nlink != 1:
            raise ValueError("installed package contains a link or special file")
        relative = path.relative_to(target).as_posix()
        if path.suffix == ".pyc" and path.parent.name == "__pycache__":
            bytecodes.append(path)
        else:
            package_files[relative] = path
    with zipfile.ZipFile(wheel) as archive:
        members: dict[str, zipfile.ZipInfo] = {}
        for info in archive.infolist():
            if not info.filename.startswith(package + "/") or info.is_dir():
                continue
            name = info.filename.removeprefix(package + "/")
            if (
                not name
                or ".." in Path(name).parts
                or name in members
                or stat.S_ISLNK(info.external_attr >> 16)
                or info.file_size > 64 * 1024 * 1024
            ):
                raise ValueError("wheel package has unsafe or duplicate members")
            members[name] = info
        if not members or set(members) != set(package_files):
            raise ValueError("installed originals differ from retained wheel members")
        for name, info in members.items():
            if hashlib.sha256(archive.read(info)).hexdigest() != regular_file_sha256(
                package_files[name]
            ):
                raise ValueError(f"installed original differs from wheel: {name}")
    verified = {
        target / candidate.path: target / candidate.source
        for candidate in bytecode_candidates(target)
    }
    if set(bytecodes) != set(verified) or any(
        source not in package_files.values() for source in verified.values()
    ):
        raise ValueError("installed package contains unverifiable bytecode")
    allowed_directories = {target}
    for path in (*package_files.values(), *bytecodes):
        allowed_directories.update(
            parent for parent in path.parents if parent.is_relative_to(target)
        )
    if directories != allowed_directories:
        raise ValueError("installed package contains an unexplained directory")
    return [asdict(record) for record in records], len(bytecodes)


def snapshot(
    repository: Path,
    target: Path,
    *,
    lease_fd: int | None = None,
    prior_review: Path | None = None,
    prior_completion: Path | None = None,
    prior_index: Path | None = None,
) -> dict[str, object]:
    """Create a read-only, fail-closed description of one eligible tree."""
    repository_input = repository.absolute()
    try:
        target_relative = target.absolute().relative_to(repository_input / "results")
    except ValueError as error:
        raise ValueError("target is outside results") from error
    repository = repository_input.resolve(strict=True)
    results = repository / "results"
    target = results / target_relative
    if results.is_symlink() or not results.is_dir() or target.is_symlink():
        raise ValueError("results and target must be real directories")
    if not target.is_dir() or target.resolve(strict=True) != target:
        raise ValueError("target or one of its parents is linked or missing")
    try:
        relative = target.relative_to(results)
    except ValueError as error:
        raise ValueError("target is outside results") from error
    parts = relative.parts
    if (
        len(parts) != 11
        or parts[0] != "runs"
        or not _RUN.fullmatch(parts[1])
        or parts[2] not in {"package-pure", "package-native", "package"}
        or parts[3:7] != ("checks", "package_release", "installed", "environment")
        or parts[7] != "lib"
        or not re.fullmatch(r"python[0-9]+\.[0-9]+", parts[8])
        or parts[9] != "site-packages"
        or parts[10] not in {"number_compiler", "pip"}
    ):
        raise ValueError("target is not a known installed package tree")
    pip_copy = parts[10] == "pip"
    if pip_copy and (
        prior_review is None or prior_completion is None or prior_index is None
    ):
        raise ValueError(
            "pip retirement requires its prior review, completion and index"
        )
    if not pip_copy and (
        prior_review is not None
        or prior_completion is not None
        or prior_index is not None
    ):
        raise ValueError("prior retirement records apply only to pip")
    if subprocess.check_output(
        ["git", "ls-files", "--", "results"], cwd=repository, timeout=30
    ):
        raise ValueError("tracked results require manual retention")
    ignored = subprocess.run(
        ["git", "check-ignore", "-q", "results/"],
        cwd=repository,
        check=False,
        timeout=30,
    )
    if ignored.returncode != 0:
        raise ValueError("results are not wholly ignored")
    run = results / "runs" / parts[1]
    if "runs/" + run.name in maintained_references(repository):
        raise ValueError("maintained source references this run")
    active = paths_in_use(
        results, held_directory=None if lease_fd is None else (lease_fd, run)
    )
    run_rel = "runs/" + run.name
    if any(
        not path
        or path == run_rel
        or path.startswith(run_rel + "/")
        or run_rel.startswith(path + "/")
        for path in active
    ):
        raise ValueError("a live process references this run")
    manifest_path = run / "manifest.json"
    manifest = read_receipt(manifest_path)
    source_value = manifest.get("git_source_before")
    source = string_keyed_mapping(source_value)
    if (
        manifest.get("outcome") != "failed"
        or type(manifest.get("source_root")) is not str
        or not Path(str(manifest["source_root"])).is_absolute()
        or manifest.get("evidence_mode") not in ("acceptance", "development")
        or manifest.get("acceptance_verified") is not False
        or manifest.get("cacheable") is not False
        or manifest.get("reusable") is not False
        or manifest.get("git_identity_unchanged") is not True
        or not isinstance(manifest.get("finished_at"), str)
        or not isinstance(manifest.get("command"), list)
        or not isinstance(manifest.get("tool_versions"), dict)
        or not isinstance(manifest.get("limits"), dict)
        or type(source_value) is not dict
        or source is None
        or source != manifest.get("git_source_after")
        or source.get("git_dirty") is not False
    ):
        raise ValueError("run lacks a completed nonreusable failed receipt")
    commit, tree = source.get("git_commit"), source.get("git_tree")
    if (
        type(commit) is not str
        or not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit)
        or type(tree) is not str
    ):
        raise ValueError("run source identity is incomplete")
    current = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True, timeout=30
    ).strip()
    if commit == current:
        raise ValueError("current-source runs are protected")
    actual_tree = subprocess.check_output(
        ["git", "rev-parse", "--verify", commit + "^{tree}"],
        cwd=repository,
        text=True,
        timeout=30,
    ).strip()
    if tree != actual_tree:
        raise ValueError("source commit and tree do not match")
    locks = subprocess.check_output(
        [
            "git",
            "ls-tree",
            "-r",
            commit,
            "--",
            "pyproject.toml",
            "devtools/typing/package-lock.json",
            "uv.lock",
        ],
        cwd=repository,
        text=True,
        timeout=30,
    )
    if not locks or "pyproject.toml" not in locks:
        raise ValueError("source lock identity is unavailable")
    release = run / parts[2] / "checks" / "package_release"
    verification_path = release / "verification.json"
    verification = read_receipt(verification_path)
    wheel_name = verification.get("wheel")
    if (
        type(wheel_name) is not str
        or Path(wheel_name).name != wheel_name
        or not wheel_name.endswith(".whl")
    ):
        raise ValueError("wheel identity is unavailable")
    wheel = release / wheel_name
    wheel_sha = regular_file_sha256(wheel)
    if verification.get("wheel_sha256") != wheel_sha:
        raise ValueError("current wheel digest does not match its receipt")
    installed_python = verification.get("installed_python")
    smoke_value = verification.get("smoke")
    smoke = string_keyed_mapping(smoke_value)
    if (
        type(installed_python) is not str
        or type(smoke_value) is not dict
        or smoke is None
        or smoke.get("installed_path")
        != str(target.parent / "number_compiler" / "__init__.py")
    ):
        raise ValueError("installed package binding differs")
    interpreter = Path(installed_python)
    environment = release / "installed" / "environment"
    if (
        not interpreter.is_relative_to(environment / "bin")
        or not interpreter.exists()
        or (not pip_copy and not (target / "__init__.py").is_file())
    ):
        raise ValueError("current installed artifacts are missing")
    receipt_path = run / (parts[2] + ".json")
    receipt = read_receipt(receipt_path)
    if (
        receipt.get("outcome") != "completed"
        or receipt.get("child_returncode") != 0
        or receipt.get("cleanup_confirmed") is not True
        or not isinstance(receipt.get("command"), list)
    ):
        raise ValueError("package command receipt is incomplete")
    config = environment / "pyvenv.cfg"
    config_sha = regular_file_sha256(config)
    config_text = config.read_text(encoding="utf-8")
    interpreter_target = interpreter.resolve(strict=True)
    values: dict[str, str] = {}
    for line in config_text.splitlines():
        key, separator, value = line.partition(" = ")
        if separator:
            if key in values:
                raise ValueError("duplicate environment configuration")
            values[key] = value
    executable = values.get("executable")
    if (
        values.get("include-system-site-packages") != "false"
        or not executable
        or Path(executable).resolve(strict=True) != interpreter_target
        or not values.get("version")
    ):
        raise ValueError("installed interpreter does not match its environment")
    interpreter_sha = regular_file_sha256(interpreter_target)
    pip_inputs: dict[str, object] | None = None
    if pip_copy:
        from devtools.maintenance.installed_pip_inputs import verify_pip_inputs

        if prior_review is None or prior_completion is None or prior_index is None:
            raise AssertionError("pip prior records were not admitted")
        source_dict = dict(source)
        pip_wheel, pip_inputs = verify_pip_inputs(
            repository,
            target,
            prior_review,
            prior_completion,
            prior_index,
            source_dict,
            verification,
            interpreter_target,
            config,
            manifest_path,
            receipt_path,
        )
        records, bytecodes = wheel_tree_records(
            results, target, pip_wheel, package="pip"
        )
    else:
        records, bytecodes = wheel_tree_records(results, target, wheel)
    deps = _receipt_dependencies(results, run, target)
    tree_hash = hashlib.sha256(
        json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "schema": 1,
        "kind": "historical-installed-pip-retirement"
        if pip_copy
        else "historical-installed-package-retirement",
        "valid_acceptance": False,
        "repository": str(repository),
        "current_commit": current,
        "target": relative.as_posix(),
        "source": source,
        "historical_source_root": manifest["source_root"],
        "source_pin": "refs/retention/source/" + commit,
        "source_locks": locks,
        "command": manifest["command"],
        "tool_versions": manifest["tool_versions"],
        "limits": manifest["limits"],
        "run_outcome": manifest["outcome"],
        "evidence_mode": manifest["evidence_mode"],
        "finished_at": manifest["finished_at"],
        "manifest_sha256": regular_file_sha256(manifest_path),
        "package_receipt_sha256": regular_file_sha256(receipt_path),
        "package_command": receipt["command"],
        "package_outcome": receipt["outcome"],
        "verification_sha256": regular_file_sha256(verification_path),
        "wheel": wheel.relative_to(results).as_posix(),
        "wheel_sha256": wheel_sha,
        "installed_python": installed_python,
        "interpreter_target": str(interpreter_target),
        "interpreter_sha256": interpreter_sha,
        "environment_config": config_text,
        "environment_config_sha256": config_sha,
        "installed_path": smoke["installed_path"],
        "dependencies": deps,
        "payload_tree_sha256": tree_hash,
        "payload_files": sum(item["kind"] == "file" for item in records),
        "payload_bytes": sum(
            size for item in records if type(size := item["bytes"]) is int
        ),
        "bytecodes": bytecodes,
        **({"pip_inputs": pip_inputs} if pip_inputs is not None else {}),
    }


def _write_once(repository: Path, path: Path, value: dict[str, object]) -> None:
    destination = external_destination(repository, path)
    data = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    fd = os.open(
        destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o400
    )
    with os.fdopen(fd, "wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    directory = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def plan(
    repository: Path,
    target: Path,
    receipt: Path,
    *,
    prior_review: Path | None = None,
    prior_completion: Path | None = None,
    prior_index: Path | None = None,
) -> dict[str, object]:
    value = snapshot(
        repository,
        target,
        prior_review=prior_review,
        prior_completion=prior_completion,
        prior_index=prior_index,
    )
    _write_once(repository, receipt, value)
    return value


def apply(
    repository: Path,
    receipt: Path,
    completion: Path,
    *,
    acknowledge_external: bool = False,
) -> dict[str, object]:
    if type(acknowledge_external) is not bool:
        raise TypeError("external reconciliation acknowledgement must be bool")
    repository = repository.resolve(strict=True)
    if receipt.is_symlink():
        raise ValueError("receipt must be an external regular file")
    receipt = receipt.resolve(strict=True)
    if receipt == repository or repository in receipt.parents:
        raise ValueError("receipt must be an external regular file")
    reviewed = read_receipt(receipt)
    review_sha = regular_file_sha256(receipt)
    target_name = reviewed.get("target")
    if (
        type(target_name) is not str
        or Path(target_name).is_absolute()
        or ".." in Path(target_name).parts
    ):
        raise ValueError("invalid reviewed target")
    target = repository / "results" / target_name
    parts = Path(target_name).parts
    if len(parts) < 2 or parts[0] != "runs" or not _RUN.fullmatch(parts[1]):
        raise ValueError("invalid reviewed run")
    run = repository / "results" / "runs" / parts[1]
    fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return _apply_locked(
            repository,
            receipt,
            completion,
            reviewed,
            review_sha,
            target,
            run,
            fd,
            acknowledge_external,
        )
    finally:
        os.close(fd)


def _apply_locked(
    repository: Path,
    receipt: Path,
    completion: Path,
    reviewed: dict[str, object],
    review_sha: str,
    target: Path,
    run: Path,
    fd: int,
    acknowledge_external: bool,
) -> dict[str, object]:
    target_name = str(reviewed["target"])
    pip_value = reviewed.get("pip_inputs")
    pip_inputs = string_keyed_mapping(pip_value)
    if pip_value is not None and pip_inputs is None:
        raise ValueError("reviewed pip inputs are invalid")
    prior_review: Path | None = None
    prior_completion: Path | None = None
    prior_index: Path | None = None
    if pip_inputs is not None:
        review_name, completion_name, index_name = (
            pip_inputs.get("prior_review"),
            pip_inputs.get("prior_completion"),
            pip_inputs.get("prior_index"),
        )
        if (
            type(review_name) is not str
            or type(completion_name) is not str
            or type(index_name) is not str
        ):
            raise ValueError("reviewed pip records are invalid")
        prior_review, prior_completion = Path(review_name), Path(completion_name)
        prior_index = Path(index_name)
    if (
        snapshot(
            repository,
            target,
            lease_fd=fd,
            prior_review=prior_review,
            prior_completion=prior_completion,
            prior_index=prior_index,
        )
        != reviewed
    ):
        raise ValueError("retirement review is stale")
    dependencies = reviewed.get("dependencies")
    if not is_object_list_instance(dependencies) or type(dependencies) is not list:
        raise ValueError("reviewed dependency inventory is invalid")
    if not acknowledge_external and any(
        type(item) is dict
        and (row := string_keyed_mapping(item)) is not None
        and row.get("relation") == "unscanned_external_directory"
        for item in dependencies
    ):
        raise ValueError(
            "external directories require explicit reconciliation acknowledgement"
        )
    records = inventory_files(repository / "results", target)
    digest = hashlib.sha256(
        json.dumps(
            [asdict(item) for item in records], sort_keys=True, separators=(",", ":")
        ).encode()
    ).hexdigest()
    if digest != reviewed.get("payload_tree_sha256"):
        raise ValueError("payload changed after review")
    completion_path = external_destination(repository, completion)
    if run.stat().st_ino != os.fstat(fd).st_ino:
        raise ValueError("run changed while retirement was reviewed")
    run_rel = "runs/" + run.name
    if any(
        not path
        or path == run_rel
        or path.startswith(run_rel + "/")
        or run_rel.startswith(path + "/")
        for path in paths_in_use(repository / "results", held_directory=(fd, run))
    ):
        raise ValueError("a process still references this run")
    source_value = reviewed.get("source")
    source = string_keyed_mapping(source_value)
    pin = reviewed.get("source_pin")
    if (
        type(source_value) is not dict
        or source is None
        or type(pin) is not str
        or type(source.get("git_commit")) is not str
    ):
        raise ValueError("reviewed source pin is invalid")
    commit = source["git_commit"]
    if type(commit) is not str:
        raise ValueError("reviewed source commit is invalid")
    if pin != "refs/retention/source/" + commit:
        raise ValueError("reviewed source pin differs")
    previous = subprocess.run(
        ["git", "rev-parse", "--verify", pin],
        cwd=repository,
        text=True,
        capture_output=True,
        timeout=30,
        check=False,
    )
    if previous.returncode == 0 and previous.stdout.strip() != commit:
        raise ValueError("existing source pin names a different commit")
    if previous.returncode not in (0, 128):
        raise ValueError("source pin cannot be inspected")
    subprocess.run(
        ["git", "update-ref", pin, commit, commit if previous.returncode == 0 else ""],
        cwd=repository,
        timeout=30,
        check=True,
    )
    pinned = subprocess.check_output(
        ["git", "rev-parse", "--verify", pin + "^{commit}"],
        cwd=repository,
        text=True,
        timeout=30,
    ).strip()
    if pinned != commit:
        raise ValueError("source pin could not be authenticated")
    if regular_file_sha256(receipt) != review_sha:
        raise ValueError("review changed during retirement")
    completion_fd = reserve_completion(completion_path)
    try:
        for item in sorted(
            records, key=lambda row: len(Path(row.path).parts), reverse=True
        ):
            path = repository / "results" / item.path
            if any(
                parent.is_symlink()
                for parent in path.parents
                if parent.is_relative_to(repository / "results")
            ):
                raise ValueError("payload changed during retirement")
            if item.kind == "directory":
                path.rmdir()
            else:
                if file_record(repository / "results", path) != item:
                    raise ValueError("payload changed during retirement")
                path.unlink()
        result: dict[str, object] = {
            "schema": 1,
            "kind": "historical-retirement-complete",
            "valid_acceptance": False,
            "review_sha256": review_sha,
            "target": target_name,
            "external_reconciliation_acknowledged": acknowledge_external,
        }
        write_completion(completion_fd, result)
    finally:
        os.close(completion_fd)
    return result


# Shared by the narrowly scoped functional-wheel retirement owner.
receipt_dependencies = _receipt_dependencies
write_review = _write_once


def inspect_paths_in_use(
    scope: Path, *, held_directory: tuple[int, Path] | None = None
) -> tuple[str, ...]:
    return paths_in_use(scope, held_directory=held_directory)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--plan", type=Path, help="inspect an installation or wheel")
    group.add_argument("--apply", type=Path, help="apply an external review")
    group.add_argument("--verify-replay", type=Path, help="verify compact replay")
    parser.add_argument("--receipt", type=Path, help="new immutable receipt")
    parser.add_argument("--prior-review", type=Path, help="prior payload review")
    parser.add_argument("--prior-completion", type=Path, help="prior completion")
    parser.add_argument("--prior-index", type=Path, help="prior pip index")
    parser.add_argument("--completion", type=Path, help="new completion record")
    parser.add_argument("--recovery", type=Path, help="functional rebuild report")
    parser.add_argument("--rebuilt", type=Path, help="retained rebuilt pure wheel")
    parser.add_argument(
        "--acknowledge-external-references",
        action="store_true",
        help="confirm that every unscanned external directory in the review was reconciled",
    )
    options = parser.parse_args()
    root = repository_root()
    if options.verify_replay:
        from devtools.maintenance import compact_replay_retirement

        result = compact_replay_retirement.verify_dispatch(root, options, parser)
    elif options.plan:
        if (
            options.receipt is None
            or options.completion is not None
            or options.acknowledge_external_references
        ):
            parser.error("--plan requires --receipt")
        if options.recovery is not None or options.rebuilt is not None:
            from devtools.maintenance import replay_wheel_retirement

            result = replay_wheel_retirement.plan_dispatch(root, options, parser)
        elif options.plan.name == "environment" or options.plan.suffix == ".whl":
            from devtools.maintenance import failed_build_retirement

            result = failed_build_retirement.plan_dispatch(root, options, parser)
        else:
            result = plan(
                root,
                options.plan,
                options.receipt,
                prior_review=options.prior_review,
                prior_completion=options.prior_completion,
                prior_index=options.prior_index,
            )
    else:
        if (
            options.completion is None
            or options.receipt is not None
            or options.prior_review is not None
            or options.prior_completion is not None
            or options.prior_index is not None
            or options.recovery is not None
            or options.rebuilt is not None
        ):
            parser.error("--apply requires --completion")
        kind = read_receipt(options.apply).get("kind")
        if kind in (
            "historical-functional-wheel-retirement",
            "historical-replay-wheel-retirement",
            "historical-compact-record-retirement",
            "historical-failed-environment-retirement",
            "historical-failed-wheel-retirement",
            "historical-standalone-wheel-retirement",
        ):
            from devtools.maintenance import (
                compact_replay_retirement,
                failed_build_retirement,
                functional_wheel_retirement,
                replay_wheel_retirement,
                standalone_wheel_retirement,
            )

            if kind == "historical-standalone-wheel-retirement":
                handler = standalone_wheel_retirement.apply
            elif kind in (
                "historical-failed-environment-retirement",
                "historical-failed-wheel-retirement",
            ):
                handler = failed_build_retirement.apply
            elif kind == "historical-compact-record-retirement":
                handler = compact_replay_retirement.apply_cleanup
            elif kind == "historical-replay-wheel-retirement":
                handler = replay_wheel_retirement.apply
            else:
                handler = functional_wheel_retirement.apply
        else:
            handler = apply
        result = handler(
            root,
            options.apply,
            options.completion,
            acknowledge_external=options.acknowledge_external_references,
        )
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
