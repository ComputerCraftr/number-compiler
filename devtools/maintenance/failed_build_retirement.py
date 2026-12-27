"""Review disposable environments and wheels from completed failed runs."""

from __future__ import annotations

import argparse
import base64
import csv
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import venv
from dataclasses import asdict
from email.parser import BytesParser
from pathlib import Path
from types import SimpleNamespace

from devtools.checks.run_retention import bytecode_candidates
from devtools.maintenance import installed_payload_retirement as owner
from devtools.maintenance.artifact_retention import (
    external_destination,
    file_record,
    inventory_files,
    maintained_references,
    reserve_completion,
    write_completion,
)
from devtools.maintenance.functional_wheel_retirement import (
    external_recovery_file,
    historical_run_pattern,
    refuse_reusable_receipts,
)
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


def _metadata(path: Path) -> tuple[str, str]:
    if path.is_symlink() or not path.is_file() or path.stat().st_size > 2 * 1024 * 1024:
        raise ValueError("installed metadata is linked or oversized")
    message = BytesParser().parsebytes(path.read_bytes(), headersonly=True)
    name, version = message.get_all("Name", []), message.get_all("Version", [])
    if (
        len(name) != 1
        or len(version) != 1
        or type(name[0]) is not str
        or type(version[0]) is not str
    ):
        raise ValueError("installed metadata identity is invalid")
    return str(name[0]).lower().replace("_", "-"), str(version[0])


def _environment_files(
    environment: Path, prior: dict[str, object], wheel_name: str
) -> tuple[str, int, int, int, dict[str, str], dict[str, str]]:
    """Recognize venv scaffold and RECORD-backed generated package content."""
    prior_target = prior.get("target")
    if type(prior_target) is not str:
        raise ValueError("prior installed package target is missing")
    # The checked package path is supplied explicitly by the prior receipt.
    installed_path = prior.get("installed_path")
    if type(installed_path) is not str:
        raise ValueError("prior installed path is missing")
    package = Path(installed_path).parent
    if (
        not package.is_relative_to(environment)
        or package.name != "number_compiler"
        or package.exists()
        or package.is_symlink()
    ):
        raise ValueError("prior package retirement is incomplete")
    site = package.parent
    if (
        site.resolve(strict=True) != site
        or (environment / "bin").resolve(strict=True) != environment / "bin"
    ):
        raise ValueError("installed environment has linked parents")
    if site.name != "site-packages" or site.parent.parent.name != "lib":
        raise ValueError("installed site geometry differs")
    python_name = site.parent.name
    if not re.fullmatch(r"python[0-9]+\.[0-9]+", python_name):
        raise ValueError("installed Python geometry differs")
    expected_config = prior.get("environment_config_sha256")
    if owner.regular_file_sha256(environment / "pyvenv.cfg") != expected_config:
        raise ValueError("venv configuration changed")
    if (
        (environment / ".gitignore").read_bytes()
        != b"# Created by venv; see https://docs.python.org/3/library/venv.html\n*\n"
    ):
        raise ValueError("venv gitignore changed")
    interpreter_target = prior.get("interpreter_target")
    if type(interpreter_target) is not str:
        raise ValueError("historical interpreter identity is missing")
    interpreter = Path(interpreter_target)
    if owner.regular_file_sha256(interpreter) != prior.get("interpreter_sha256"):
        raise ValueError("historical interpreter changed")
    links = {"python", "python3", python_name}
    permitted: set[Path] = {environment / "pyvenv.cfg", environment / ".gitignore"}
    for name in links:
        path = environment / "bin" / name
        if not path.is_symlink() or path.resolve(strict=True) != interpreter.resolve(
            strict=True
        ):
            raise ValueError("venv interpreter link changed")
        permitted.add(path)
    version = string_keyed_mapping(prior.get("tool_versions"))
    if (
        version is None
        or version.get("python") != sys.version.split()[0]
        or os.name != "posix"
    ):
        raise ValueError("venv script template authority differs")
    scripts_root = Path(venv.__file__).parent / "scripts"
    template_hashes: dict[str, str] = {}
    for group, names in (
        ("common", ("activate", "Activate.ps1", "activate.fish")),
        ("posix", ("activate.csh",)),
    ):
        for name in names:
            template = scripts_root / group / name
            template_hashes[group + "/" + name] = owner.regular_file_sha256(template)
            context = SimpleNamespace(
                env_dir=str(environment),
                env_name=environment.name,
                prompt=environment.name,
                bin_name="bin",
                env_exe=str(environment / "bin" / "python"),
                script_path=str(template),
            )
            expected = (
                venv.EnvBuilder()
                .replace_variables(template.read_bytes().decode("utf-8"), context)
                .encode()
            )
            path = environment / "bin" / name
            if path.is_symlink() or path.read_bytes() != expected:
                raise ValueError("venv activation script changed")
            permitted.add(path)
    candidates = {site / item.path for item in bytecode_candidates(site)}
    dist_infos = tuple(sorted(site.glob("*.dist-info")))
    if len(dist_infos) != 2:
        raise ValueError("installed distributions are not the expected pair")
    if any(
        path.is_symlink() or not path.is_dir() or path.resolve(strict=True) != path
        for path in dist_infos
    ):
        raise ValueError("installed distribution directory is linked")
    identities = {_metadata(path / "METADATA")[0]: path for path in dist_infos}
    if set(identities) != {"pip", "number-compiler"}:
        raise ValueError("installed distribution identity differs")
    versions = {
        name: _metadata(path / "METADATA")[1] for name, path in identities.items()
    }
    package_version = versions["number-compiler"]
    if not wheel_name.startswith("number_compiler-" + package_version + "-"):
        raise ValueError("installed package version differs")
    seen: set[Path] = set()
    for dist in dist_infos:
        record = dist / "RECORD"
        if (
            record.is_symlink()
            or not record.is_file()
            or record.stat().st_size > 64 * 1024 * 1024
        ):
            raise ValueError("installed RECORD is linked or oversized")
        if (
            (dist / "INSTALLER").is_symlink()
            or (dist / "INSTALLER").stat().st_size != 4
            or (dist / "INSTALLER").read_bytes() != b"pip\n"
        ):
            raise ValueError("installed distribution provenance differs")
        with record.open(newline="", encoding="utf-8") as stream:
            for row_number, row in enumerate(csv.reader(stream), start=1):
                if (
                    row_number > 100_000
                    or len(row) != 3
                    or not row[0]
                    or len(row[0]) > 4096
                    or Path(row[0]).is_absolute()
                ):
                    raise ValueError("installed RECORD row is invalid")
                path = Path(os.path.abspath(site / row[0]))
                if not path.is_relative_to(environment) or path in seen:
                    raise ValueError("installed RECORD path is invalid or duplicate")
                seen.add(path)
                if not path.exists():
                    if path.is_relative_to(package):
                        continue
                    raise ValueError("installed RECORD member is missing")
                if (
                    path.is_symlink()
                    or not path.is_file()
                    or path.resolve(strict=True) != path
                    or path.stat().st_nlink != 1
                ):
                    raise ValueError("installed RECORD member is linked or invalid")
                if path.stat().st_size > 64 * 1024 * 1024:
                    raise ValueError("installed RECORD member is oversized")
                if row[1]:
                    with path.open("rb") as member:
                        digest = (
                            base64.urlsafe_b64encode(
                                hashlib.file_digest(member, "sha256").digest()
                            )
                            .rstrip(b"=")
                            .decode()
                        )
                    if row[1] != "sha256=" + digest or row[2] != str(
                        path.stat().st_size
                    ):
                        raise ValueError("installed RECORD member changed")
                elif row[2] or (path != record and path not in candidates):
                    raise ValueError("unverified installed RECORD member")
                permitted.add(path)
        if record not in seen:
            raise ValueError("installed RECORD self entry is missing")
    finder = site / ".DS_Store"
    if finder.exists() or finder.is_symlink():
        if (
            finder.is_symlink()
            or not finder.is_file()
            or finder.stat().st_nlink != 1
            or not 32 <= finder.stat().st_size <= 16 * 1024 * 1024
            or finder.read_bytes()[:8] != b"\x00\x00\x00\x01Bud1"
        ):
            raise ValueError("Finder metadata is not a regular generated file")
        permitted.add(finder)
    records = inventory_files(environment, environment)
    directories = {environment, environment / "include"}
    for path in permitted:
        directories.update(
            parent for parent in path.parents if parent.is_relative_to(environment)
        )
    for item in records:
        path = environment / item.path
        if item.kind == "directory":
            if path not in directories:
                raise ValueError("unknown installed environment directory")
        elif path not in permitted:
            raise ValueError("unknown installed environment original")
        elif item.kind == "file" and path.stat().st_nlink != 1:
            raise ValueError("installed environment contains a hard link")
    encoded = json.dumps(
        [asdict(row) for row in records], sort_keys=True, separators=(",", ":")
    ).encode()
    return (
        hashlib.sha256(encoded).hexdigest(),
        len(records),
        sum(row.bytes for row in records),
        sum(row.allocated_bytes for row in records),
        versions,
        template_hashes,
    )


def snapshot(
    repository: Path,
    target: Path,
    prior_review: Path,
    prior_completion: Path,
    *,
    lease_fd: int | None = None,
) -> dict[str, object]:
    """Bind one failed-run environment or its subsequently retired wheel."""
    repository = repository.resolve(strict=True)
    results = repository / "results"
    target = target.absolute()
    if (
        results.is_symlink()
        or not results.is_dir()
        or target.resolve(strict=True) != target
    ):
        raise ValueError("candidate or results is linked")
    try:
        relative = target.relative_to(results)
    except ValueError as error:
        raise ValueError("candidate is outside results") from error
    parts = relative.parts
    if (
        len(parts) not in (6, 7)
        or parts[0] != "runs"
        or not historical_run_pattern.fullmatch(parts[1])
        or parts[2] not in ("package-native", "package-pure")
        or parts[3:5] != ("checks", "package_release")
    ):
        raise ValueError("candidate is not a failed package artifact")
    environment = len(parts) == 7
    if environment:
        if parts[5:] != ("installed", "environment") or not target.is_dir():
            raise ValueError("candidate is not an installed environment")
    elif (
        not parts[5].endswith(".whl")
        or not target.is_file()
        or target.stat().st_nlink != 1
    ):
        raise ValueError("candidate is not a single-link wheel")
    if (
        subprocess.check_output(["git", "ls-files", "--", "results"], cwd=repository)
        or subprocess.run(
            ["git", "check-ignore", "-q", "results/"], cwd=repository, check=False
        ).returncode
    ):
        raise ValueError("results are tracked or not ignored")
    run = results / "runs" / parts[1]
    run_rel = "runs/" + parts[1]
    refuse_reusable_receipts(run)
    worktrees = subprocess.check_output(
        ["git", "worktree", "list", "--porcelain", "-z"], cwd=repository
    )
    entries = [
        os.fsdecode(field[9:])
        for field in worktrees.split(b"\0")
        if field.startswith(b"worktree ")
    ]
    if not entries:
        raise ValueError("registered worktrees are unavailable")
    for entry in entries:
        checkout = Path(entry)
        if (
            not checkout.is_absolute()
            or not checkout.is_dir()
            or checkout.resolve(strict=True) != checkout
        ):
            raise ValueError("registered worktree is missing or linked")
        if run_rel in maintained_references(checkout):
            raise ValueError("maintained worktree references this run")
        if checkout != repository:
            alias = checkout / "results" / relative
            if alias.resolve(strict=False) == target:
                raise ValueError("another worktree aliases this candidate")
    held = None if lease_fd is None else (lease_fd, run)
    active = owner.inspect_paths_in_use(results, held_directory=held)
    if any(
        not path
        or path == run_rel
        or path.startswith(run_rel + "/")
        or run_rel.startswith(path + "/")
        for path in active
    ):
        raise ValueError("a live process references this run")
    prior_review = external_recovery_file(repository, prior_review)
    prior_completion = external_recovery_file(repository, prior_completion)
    prior = owner.read_receipt(prior_review)
    done = owner.read_receipt(prior_completion)
    env_review: dict[str, object] | None = None
    if not environment:
        env_review = prior
        if (
            prior.get("kind") != "historical-failed-environment-retirement"
            or prior.get("valid_acceptance") is not False
            or prior.get("fresh_validation_required") is not True
            or prior.get("repository") != str(repository)
            or done.get("kind") != "historical-failed-build-retirement-complete"
            or done.get("valid_acceptance") is not False
            or done.get("fresh_validation_required") is not True
            or done.get("review_sha256") != owner.regular_file_sha256(prior_review)
            or done.get("target") != prior.get("target")
        ):
            raise ValueError("prior environment retirement is incomplete")
        environment_path = results / str(prior.get("target"))
        if (
            environment_path != target.parent / "installed" / "environment"
            or environment_path.exists()
            or environment_path.is_symlink()
        ):
            raise ValueError("prior environment retirement target differs")
        original_review = external_recovery_file(
            repository, Path(str(prior.get("prior_review")))
        )
        original_completion = external_recovery_file(
            repository, Path(str(prior.get("prior_completion")))
        )
        if owner.regular_file_sha256(original_review) != prior.get(
            "prior_review_sha256"
        ) or owner.regular_file_sha256(original_completion) != prior.get(
            "prior_completion_sha256"
        ):
            raise ValueError("prior package retirement evidence changed")
        prior = owner.read_receipt(original_review)
        done = owner.read_receipt(original_completion)
        package_review_sha = owner.regular_file_sha256(original_review)
    else:
        environment_path = target
        package_review_sha = owner.regular_file_sha256(prior_review)
    prior_target = prior.get("target")
    if (
        prior.get("kind") != "historical-installed-package-retirement"
        or prior.get("valid_acceptance") is not False
        or prior.get("repository") != str(repository)
        or type(prior_target) is not str
        or ".." in Path(prior_target).parts
        or Path(prior_target).is_absolute()
        or not (results / prior_target).is_relative_to(environment_path)
        or prior.get("installed_path") != str(results / prior_target / "__init__.py")
        or (results / prior_target).name != "number_compiler"
        or (results / prior_target).exists()
        or (results / prior_target).is_symlink()
        or done.get("kind") != "historical-retirement-complete"
        or done.get("valid_acceptance") is not False
        or done.get("target") != prior_target
        or done.get("review_sha256") != package_review_sha
    ):
        raise ValueError("prior installed package retirement is incomplete")
    manifest_path = run / "manifest.json"
    manifest = owner.read_receipt(manifest_path)
    source = string_keyed_mapping(manifest.get("git_source_before"))
    if (
        source is None
        or source != prior.get("source")
        or source != manifest.get("git_source_after")
        or manifest.get("outcome") != "failed"
        or manifest.get("reusable") is not False
        or manifest.get("cacheable") is not False
        or manifest.get("acceptance_verified") is not False
        or manifest.get("git_identity_unchanged") is not True
        or source.get("git_dirty") is not False
        or owner.regular_file_sha256(manifest_path) != prior.get("manifest_sha256")
    ):
        raise ValueError("failed-run provenance changed")
    commit = source.get("git_commit")
    if type(commit) is not str or not re.fullmatch(
        r"[0-9a-f]{40}|[0-9a-f]{64}", commit
    ):
        raise ValueError("failed-run source commit is invalid")
    if (
        subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repository, text=True
        ).strip()
        == commit
    ):
        raise ValueError("current source is protected")
    pin = "refs/retention/source/" + commit
    if (
        prior.get("source_pin") != pin
        or subprocess.check_output(
            ["git", "rev-parse", "--verify", pin + "^{commit}"],
            cwd=repository,
            text=True,
        ).strip()
        != commit
        or subprocess.check_output(
            ["git", "rev-parse", "--verify", commit + "^{tree}"],
            cwd=repository,
            text=True,
        ).strip()
        != source.get("git_tree")
    ):
        raise ValueError("historical source pin changed")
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
    )
    if locks != prior.get("source_locks"):
        raise ValueError("historical source locks changed")
    release = run / parts[2] / "checks" / "package_release"
    verification_path = release / "verification.json"
    verification = owner.read_receipt(verification_path)
    wheel_name = verification.get("wheel")
    wheel_path = release / str(wheel_name)
    if (
        type(wheel_name) is not str
        or Path(wheel_name).name != wheel_name
        or not wheel_name.endswith(".whl")
        or verification.get("wheel_sha256") != prior.get("wheel_sha256")
        or verification.get("installed_python") != prior.get("installed_python")
        or prior.get("wheel") != wheel_path.relative_to(results).as_posix()
        or owner.regular_file_sha256(verification_path)
        != prior.get("verification_sha256")
        or owner.regular_file_sha256(run / (parts[2] + ".json"))
        != prior.get("package_receipt_sha256")
    ):
        raise ValueError("historical package receipt changed")
    package_receipt = owner.read_receipt(run / (parts[2] + ".json"))
    if (
        package_receipt.get("outcome") != "completed"
        or package_receipt.get("child_returncode") != 0
        or package_receipt.get("cleanup_confirmed") is not True
    ):
        raise ValueError("historical package command was not completed")
    if environment:
        (
            payload_digest,
            payload_count,
            payload_bytes,
            allocated_bytes,
            installed_versions,
            template_hashes,
        ) = _environment_files(target, prior, wheel_name)
    else:
        if target != wheel_path or owner.regular_file_sha256(target) != prior.get(
            "wheel_sha256"
        ):
            raise ValueError("wheel differs from its recorded receipt")
        if (
            env_review is None
            or env_review.get("source") != source
            or env_review.get("wheel_sha256") != prior.get("wheel_sha256")
        ):
            raise ValueError("prior environment source or wheel differs")
        recorded_versions = string_keyed_mapping(env_review.get("installed_versions"))
        if (
            recorded_versions is None
            or set(recorded_versions) != {"pip", "number-compiler"}
            or any(type(value) is not str for value in recorded_versions.values())
        ):
            raise ValueError("prior installed distribution versions are invalid")
        installed_versions = {
            name: str(value) for name, value in recorded_versions.items()
        }
        recorded_templates = string_keyed_mapping(
            env_review.get("venv_template_sha256")
        )
        if (
            recorded_templates is None
            or len(recorded_templates) != 4
            or any(
                type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None
                for value in recorded_templates.values()
            )
        ):
            raise ValueError("prior venv template identity is invalid")
        template_hashes = {
            name: str(value) for name, value in recorded_templates.items()
        }
        payload_digest, payload_count = owner.regular_file_sha256(target), 1
        info = target.stat()
        payload_bytes, allocated_bytes = info.st_size, info.st_blocks * 512
    dependencies = owner.receipt_dependencies(
        results, run, target, content_digest=None if environment else payload_digest
    )
    encoded = json.dumps(dependencies, sort_keys=True, separators=(",", ":")).encode()
    external = [
        item
        for item in dependencies
        if item.get("relation") == "unscanned_external_directory"
    ]
    if (
        subprocess.check_output(
            ["git", "worktree", "list", "--porcelain", "-z"], cwd=repository
        )
        != worktrees
    ):
        raise ValueError("registered worktrees changed during review")
    return {
        "schema": 1,
        "kind": "historical-failed-environment-retirement"
        if environment
        else "historical-failed-wheel-retirement",
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "repository": str(repository),
        "target": relative.as_posix(),
        "source": dict(source),
        "source_pin": pin,
        "source_locks": locks,
        "tool_versions": manifest.get("tool_versions"),
        "installed_versions": installed_versions,
        "venv_template_sha256": template_hashes,
        "interpreter_target": prior.get("interpreter_target"),
        "interpreter_sha256": prior.get("interpreter_sha256"),
        "environment_config_sha256": prior.get("environment_config_sha256"),
        "manifest_sha256": owner.regular_file_sha256(manifest_path),
        "verification_sha256": owner.regular_file_sha256(verification_path),
        "package_receipt_sha256": owner.regular_file_sha256(run / (parts[2] + ".json")),
        "wheel": wheel_path.relative_to(results).as_posix(),
        "wheel_sha256": prior["wheel_sha256"],
        "prior_review": str(prior_review),
        "prior_review_sha256": owner.regular_file_sha256(prior_review),
        "prior_completion": str(prior_completion),
        "prior_completion_sha256": owner.regular_file_sha256(prior_completion),
        "payload_sha256": payload_digest,
        "payload_count": payload_count,
        "payload_bytes": payload_bytes,
        "allocated_bytes": allocated_bytes,
        "dependency_inventory_sha256": hashlib.sha256(encoded).hexdigest(),
        "dependency_count": len(dependencies),
        "unscanned_external_directories": external,
        "worktrees_sha256": hashlib.sha256(worktrees).hexdigest(),
    }


def plan(
    repository: Path,
    target: Path,
    receipt: Path,
    *,
    prior_review: Path,
    prior_completion: Path,
) -> dict[str, object]:
    """Write one compact, immutable review without removing any payload."""
    result = snapshot(repository, target, prior_review, prior_completion)
    owner.write_review(repository, receipt, result)
    return result


def apply(
    repository: Path,
    receipt: Path,
    completion: Path,
    *,
    acknowledge_external: bool = False,
) -> dict[str, object]:
    """Recheck source, receipts, process use and payload before a scoped unlink."""
    if type(acknowledge_external) is not bool:
        raise TypeError("external reconciliation acknowledgement must be bool")
    repository = repository.resolve(strict=True)
    receipt = external_recovery_file(repository, receipt)
    review_sha = owner.regular_file_sha256(receipt)
    reviewed = owner.read_receipt(receipt)
    if (
        reviewed.get("kind")
        not in (
            "historical-failed-environment-retirement",
            "historical-failed-wheel-retirement",
        )
        or reviewed.get("valid_acceptance") is not False
    ):
        raise ValueError("invalid failed-build retirement review")
    names = [
        reviewed.get(key) for key in ("target", "prior_review", "prior_completion")
    ]
    if not all(type(name) is str for name in names):
        raise ValueError("failed-build retirement paths are invalid")
    rel, previous, previous_done = (str(name) for name in names)
    target_relative = Path(rel)
    if (
        target_relative.is_absolute()
        or ".." in target_relative.parts
        or len(target_relative.parts) < 2
        or target_relative.parts[0] != "runs"
        or not historical_run_pattern.fullmatch(target_relative.parts[1])
    ):
        raise ValueError("failed-build retirement target is invalid")
    results = repository / "results"
    target = results / target_relative
    run = results.joinpath(*target_relative.parts[:2])
    fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        observed = snapshot(
            repository, target, Path(previous), Path(previous_done), lease_fd=fd
        )
        if observed != reviewed:
            raise ValueError("failed-build retirement review is stale")
        external = reviewed.get("unscanned_external_directories")
        if not is_object_list_instance(external):
            raise ValueError("failed-build external references are invalid")
        if external and not acknowledge_external:
            raise ValueError(
                "external directories require reconciliation acknowledgement"
            )
        destination = external_destination(repository, completion)
        environment = reviewed["kind"] == "historical-failed-environment-retirement"
        records = inventory_files(target, target) if environment else ()
        if environment:
            encoded = json.dumps(
                [asdict(row) for row in records], sort_keys=True, separators=(",", ":")
            ).encode()
            if hashlib.sha256(encoded).hexdigest() != reviewed.get(
                "payload_sha256"
            ) or len(records) != reviewed.get("payload_count"):
                raise ValueError("failed environment changed")
        elif (
            owner.regular_file_sha256(target) != reviewed.get("payload_sha256")
            or target.stat().st_nlink != 1
        ):
            raise ValueError("failed wheel changed")
        if (
            run.stat().st_ino != os.fstat(fd).st_ino
            or owner.regular_file_sha256(receipt) != review_sha
        ):
            raise ValueError("failed run or review changed")
        run_rel = "runs/" + target_relative.parts[1]
        active = owner.inspect_paths_in_use(
            repository / "results", held_directory=(fd, run)
        )
        if any(
            not path
            or path == run_rel
            or path.startswith(run_rel + "/")
            or run_rel.startswith(path + "/")
            for path in active
        ):
            raise ValueError("a live process references this run")
        descriptor = reserve_completion(destination)
        try:
            if environment:
                for row in sorted(
                    records, key=lambda item: len(Path(item.path).parts), reverse=True
                ):
                    path = target / row.path
                    if any(
                        parent.is_symlink()
                        for parent in path.parents
                        if parent.is_relative_to(target)
                    ):
                        raise ValueError("failed environment changed during retirement")
                    if row.kind == "directory":
                        path.rmdir()
                    else:
                        if file_record(target, path) != row:
                            raise ValueError(
                                "failed environment changed during retirement"
                            )
                        path.unlink()
            else:
                target.unlink()
            result: dict[str, object] = {
                "schema": 1,
                "kind": "historical-failed-build-retirement-complete",
                "valid_acceptance": False,
                "fresh_validation_required": True,
                "target": rel,
                "review_sha256": review_sha,
                "external_reconciliation_acknowledged": acknowledge_external,
            }
            write_completion(descriptor, result)
        finally:
            os.close(descriptor)
        return result
    finally:
        os.close(fd)


def plan_dispatch(
    repository: Path, options: argparse.Namespace, parser: argparse.ArgumentParser
) -> dict[str, object]:
    """Use the existing prior-review flags for one disposable build artifact."""
    if (
        options.prior_review is None
        or options.prior_completion is None
        or options.prior_index is not None
    ):
        parser.error("failed build review requires prior review and completion")
    return plan(
        repository,
        options.plan,
        options.receipt,
        prior_review=options.prior_review,
        prior_completion=options.prior_completion,
    )
