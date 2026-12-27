"""Shared failed-run provenance and live-use checks for disposable payloads."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

from devtools.maintenance import installed_payload_retirement as owner
from devtools.maintenance.artifact_retention import maintained_references
from devtools.maintenance.functional_wheel_retirement import refuse_reusable_receipts


def candidate_paths(repository: Path, target: Path) -> tuple[Path, Path, Path, Path]:
    """Require an existing nonlinked target in the repository results tree."""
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
    return repository, results, target, relative


def review_authority(
    repository: Path, results: Path, target: Path, relative: Path, lease_fd: int | None
) -> bytes:
    """Bind the ignored run, registered worktrees and candidate-scoped live use."""
    parts = relative.parts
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
    return worktrees


def review_dependencies(
    repository: Path,
    results: Path,
    run: Path,
    target: Path,
    worktrees: bytes,
    *,
    content_digest: str | None,
) -> tuple[str, int, list[dict[str, object]]]:
    """Bind receipt references and reject a changed worktree inventory."""
    dependencies = owner.receipt_dependencies(
        results, run, target, content_digest=content_digest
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
    return hashlib.sha256(encoded).hexdigest(), len(dependencies), external
