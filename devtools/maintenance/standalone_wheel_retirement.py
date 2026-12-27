"""Review standalone wheels retained by failed, non-reusable runs."""

from __future__ import annotations

import fcntl
import hashlib
import os
import re
import subprocess
from pathlib import Path

from devtools.maintenance import installed_payload_retirement as owner
from devtools.maintenance.artifact_retention import (
    external_destination,
    reserve_completion,
    write_completion,
)
from devtools.maintenance.failed_build_retirement_common import (
    candidate_paths,
    review_authority,
    review_dependencies,
)
from devtools.maintenance.functional_wheel_retirement import (
    historical_run_pattern,
)
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


def snapshot(
    repository: Path, target: Path, *, lease_fd: int | None = None
) -> dict[str, object]:
    """Check source, receipts, live use and references of one standalone wheel."""
    repository, results, target, relative = candidate_paths(repository, target)
    parts = relative.parts
    if (
        len(parts) != 6
        or parts[0] != "runs"
        or not historical_run_pattern.fullmatch(parts[1])
        or parts[2:5] != ("package", "checks", "package_release")
        or not parts[5].startswith("number_compiler-")
        or not parts[5].endswith(".whl")
        or not target.is_file()
        or target.stat().st_nlink != 1
    ):
        raise ValueError("candidate is not a standalone wheel")
    run = results / "runs" / parts[1]
    worktrees = review_authority(repository, results, target, relative, lease_fd)
    manifest_path = run / "manifest.json"
    manifest = owner.read_receipt(manifest_path)
    source = string_keyed_mapping(manifest.get("git_source_before"))
    if (
        source is None
        or source != manifest.get("git_source_after")
        or manifest.get("outcome") != "failed"
        or manifest.get("reusable") is not False
        or manifest.get("cacheable") is not False
        or manifest.get("acceptance_verified") is not False
        or manifest.get("git_identity_unchanged") is not True
        or source.get("git_dirty") is not False
    ):
        raise ValueError("failed-run provenance is invalid")
    commit = source.get("git_commit")
    if type(commit) is not str or not re.fullmatch(
        r"[0-9a-f]{40}|[0-9a-f]{64}", commit
    ):
        raise ValueError("historical source commit is invalid")
    if (
        subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repository, text=True
        ).strip()
        == commit
    ):
        raise ValueError("current source is protected")
    pin = "refs/retention/source/" + commit
    if subprocess.check_output(
        ["git", "rev-parse", "--verify", pin + "^{commit}"], cwd=repository, text=True
    ).strip() != commit or subprocess.check_output(
        ["git", "rev-parse", "--verify", commit + "^{tree}"], cwd=repository, text=True
    ).strip() != source.get("git_tree"):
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
    if "\tpyproject.toml\n" not in locks:
        raise ValueError("historical build configuration missing")
    package_path = run / "package.json"
    package = owner.read_receipt(package_path)
    if (
        package.get("outcome") != "completed"
        or package.get("child_returncode") != 0
        or package.get("cleanup_confirmed") is not True
        or package.get("git_source_before") != source
        or package.get("git_source_after") != source
    ):
        raise ValueError("historical package receipt is incomplete")
    verification_path = target.parent / "verification.json"
    verification = owner.read_receipt(verification_path)
    digest = owner.regular_file_sha256(target)
    if (
        verification.get("wheel") != target.name
        or verification.get("wheel_sha256") != digest
    ):
        raise ValueError("wheel differs from verification receipt")
    smoke = string_keyed_mapping(verification.get("smoke"))
    if smoke is not None and smoke.get("installed_path") is not None:
        name = smoke.get("installed_path")
        if type(name) is not str or not Path(name).is_absolute():
            raise ValueError("historical installed path is invalid")
        installed = Path(name)
        if (
            installed.exists()
            or installed.is_symlink()
            or installed.resolve(strict=False).exists()
        ):
            raise ValueError("historical installed path still exists")
    dependency_sha, dependency_count, external = review_dependencies(
        repository, results, run, target, worktrees, content_digest=digest
    )
    info = target.stat()
    return {
        "schema": 1,
        "kind": "historical-standalone-wheel-retirement",
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "repository": str(repository),
        "target": relative.as_posix(),
        "source": dict(source),
        "source_pin": pin,
        "source_locks": locks,
        "tool_versions": manifest.get("tool_versions"),
        "manifest_sha256": owner.regular_file_sha256(manifest_path),
        "verification_sha256": owner.regular_file_sha256(verification_path),
        "package_receipt_sha256": owner.regular_file_sha256(package_path),
        "payload_sha256": digest,
        "payload_count": 1,
        "payload_bytes": info.st_size,
        "allocated_bytes": info.st_blocks * 512,
        "dependency_inventory_sha256": dependency_sha,
        "dependency_count": dependency_count,
        "unscanned_external_directories": external,
        "worktrees_sha256": hashlib.sha256(worktrees).hexdigest(),
    }


def plan(repository: Path, target: Path, receipt: Path) -> dict[str, object]:
    result = snapshot(repository, target)
    owner.write_review(repository, receipt, result)
    return result


def apply(
    repository: Path, receipt: Path, completion: Path, *, acknowledge_external: bool
) -> dict[str, object]:
    repository = repository.resolve(strict=True)
    review_sha = owner.regular_file_sha256(receipt)
    reviewed = owner.read_receipt(receipt)
    rel = reviewed.get("target")
    if (
        reviewed.get("kind") != "historical-standalone-wheel-retirement"
        or reviewed.get("valid_acceptance") is not False
        or type(rel) is not str
    ):
        raise ValueError("invalid standalone wheel review")
    relative = Path(rel)
    if (
        relative.is_absolute()
        or ".." in relative.parts
        or len(relative.parts) != 6
        or relative.parts[0] != "runs"
        or not historical_run_pattern.fullmatch(relative.parts[1])
    ):
        raise ValueError("invalid standalone wheel path")
    run = repository / "results" / "runs" / relative.parts[1]
    target = repository / "results" / relative
    fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if snapshot(repository, target, lease_fd=fd) != reviewed:
            raise ValueError("standalone wheel review is stale")
        external = reviewed.get("unscanned_external_directories")
        if not is_object_list_instance(external):
            raise ValueError("external references are invalid")
        if external and not acknowledge_external:
            raise ValueError(
                "external directories require reconciliation acknowledgement"
            )
        destination = external_destination(repository, completion)
        if (
            run.stat().st_ino != os.fstat(fd).st_ino
            or owner.regular_file_sha256(receipt) != review_sha
            or owner.regular_file_sha256(target) != reviewed.get("payload_sha256")
            or target.stat().st_nlink != 1
        ):
            raise ValueError("run, wheel or review changed")
        active = owner.inspect_paths_in_use(
            repository / "results", held_directory=(fd, run)
        )
        run_rel = "runs/" + relative.parts[1]
        if any(
            not p
            or p == run_rel
            or p.startswith(run_rel + "/")
            or run_rel.startswith(p + "/")
            for p in active
        ):
            raise ValueError("a live process references this run")
        descriptor = reserve_completion(destination)
        try:
            target.unlink()
            result: dict[str, object] = {
                "schema": 1,
                "kind": "historical-standalone-wheel-retirement-complete",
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
