"""Compact sealed development reports without granting live acceptance."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import subprocess
from pathlib import Path
from typing import Any, cast

from devtools.checks.test_run_evidence import file_sha256
from devtools.maintenance.process_usage import paths_in_use
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_dictionary,
    string_keyed_mapping,
)


def checked(path: Path) -> os.stat_result:
    i = path.lstat()
    if (
        path.resolve(strict=True) != path
        or not stat.S_ISREG(i.st_mode)
        or i.st_uid != os.getuid()
        or i.st_nlink != 1
    ):
        raise ValueError("unsafe historical report")
    return i


def read(path: Path) -> dict[str, Any]:
    if checked(path).st_size > 8 * 1024 * 1024:
        raise ValueError("oversize metadata")
    value = json.loads(path.read_bytes())
    if not isinstance(value, dict):
        raise ValueError("invalid metadata")
    return cast(dict[str, Any], value)


def historical_record(path: Path, expected: str) -> dict[str, Any] | None:
    """Read and authenticate the same stable metadata bytes without links."""
    try:
        before = checked(path)
        if before.st_size > 8 * 1024 * 1024:
            return None
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            opened = os.fstat(fd)
            if not os.path.samestat(before, opened):
                return None
            with os.fdopen(fd, "rb", closefd=False) as stream:
                data = stream.read(8 * 1024 * 1024 + 1)
            after = os.fstat(fd)
            visible = checked(path)
            if (
                len(data) > 8 * 1024 * 1024
                or hashlib.sha256(data).hexdigest() != expected
                or not os.path.samestat(after, visible)
                or (opened.st_size, opened.st_mtime_ns, opened.st_ctime_ns)
                != (after.st_size, after.st_mtime_ns, after.st_ctime_ns)
            ):
                return None
            value = json.loads(data)
            return cast(dict[str, Any], value) if isinstance(value, dict) else None
        finally:
            os.close(fd)
    except (OSError, ValueError):
        return None


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(
        ("git", "--no-replace-objects", *args), cwd=root, text=True
    ).strip()


def historical_reference_authority(
    repository: Path,
    receipts: object,
    timeout_dir: Path,
    manifest_sha: str,
    step_sha: str,
) -> dict[Path, str]:
    """Check externally reviewed nonacceptance records and a timeout identity."""
    if not all(
        re.fullmatch(r"[0-9a-f]{64}", digest) for digest in (manifest_sha, step_sha)
    ):
        raise ValueError("invalid historical review identity")
    evidence = repository.with_name("number-compiler-local-evidence")
    allowed: dict[Path, str] = {}
    if not is_object_dictionary(receipts):
        raise ValueError("invalid historical receipt entries")
    for name, digest in receipts.items():
        if (
            not isinstance(name, str)
            or Path(name).name != name
            or not isinstance(digest, str)
        ):
            raise ValueError("invalid historical receipt entry")
        if re.fullmatch(r"[0-9a-f]{64}", digest) is None:
            raise ValueError("invalid historical receipt digest")
        path = evidence / name
        record = historical_record(path, digest)
        if (
            record is not None
            and record.get("schema") == 1
            and record.get("status") == "completed"
            and record.get("valid_acceptance") is False
        ):
            allowed[path] = digest
    archive = repository.with_name("number-compiler-run-archive") / "retired"
    if (
        not timeout_dir.is_absolute()
        or not timeout_dir.is_relative_to(archive)
        or timeout_dir.name != "unit-native"
        or timeout_dir.resolve(strict=True) != timeout_dir
        or not timeout_dir.is_dir()
    ):
        raise ValueError("invalid retired timeout directory")
    if paths_in_use(timeout_dir):
        raise ValueError("retired timeout has an active process")
    manifest = timeout_dir / "manifest.json"
    step = timeout_dir / "unit.json"
    record = historical_record(manifest, manifest_sha)
    result = historical_record(step, step_sha)
    if record is None or result is None:
        raise ValueError("reviewed timeout records changed")
    source = string_keyed_mapping(record.get("git_source_before"))
    if (
        source is None
        or source.get("git_dirty") is not False
        or source != record.get("git_source_after")
        or record.get("git_identity_unchanged") is not True
        or record.get("outcome") != "failed"
        or record.get("evidence_mode") != "development"
        or any(
            record.get(key) is not False
            for key in (
                "cacheable",
                "reusable",
                "acceptance_verified",
                "durable_receipts",
            )
        )
        or result not in record.get("steps", [])
        or result.get("outcome") != "timeout"
        or result.get("cleanup_confirmed") is not True
        or result.get("name") != "unit"
        or result.get("git_source_before") != source
        or result.get("git_source_after") != source
        or result.get("git_revision_stable") is not True
        or result.get("git_state_stable_for_mode") is not True
        or not isinstance(record.get("finished_at"), str)
        or not record["finished_at"]
    ):
        raise ValueError("timeout is not an inactive historical nonacceptance")
    commit, tree = source.get("git_commit"), source.get("git_tree")
    if (
        not isinstance(commit, str)
        or not isinstance(tree, str)
        or not re.fullmatch(r"[0-9a-f]{40}", commit)
    ):
        raise ValueError("invalid timeout source")
    if git(repository, "rev-parse", commit + "^{tree}") != tree:
        raise ValueError("timeout source tree differs")
    allowed.update({manifest: manifest_sha, step: step_sha})
    return allowed


def report_group(
    repository: Path, group: Path
) -> tuple[dict[str, Any], dict[Path, str]]:
    seal = group / "integration_scoped.json"
    record = read(seal)
    source = record["source"]
    commit = source["git_commit"]
    if (
        record.get("tier") != "integration_scoped"
        or record.get("release_certified") is not False
        or source.get("git_dirty") is not False
        or not re.fullmatch("[0-9a-f]{40}", commit)
        or group.name != "quality-" + commit[:9]
        or record["incoming"]["candidate"] != commit
        or git(repository, "rev-parse", commit + "^{tree}") != source["git_tree"]
    ):
        raise ValueError("invalid scoped source")
    git(repository, "merge-base", "--is-ancestor", commit, "refs/heads/main")
    hashes = record["hashes"]
    lane = group / "unit-native"

    def metadata(name: str) -> dict[str, Any]:
        path = lane / name
        result = read(path)
        if file_sha256(path) != hashes["unit-native/" + name]:
            raise ValueError("changed run metadata")
        return result

    manifest = metadata("manifest.json")
    summary = metadata("unit-workers/summary.json")
    step = metadata("unit.json")
    if (
        any(
            manifest.get(k) is not False
            for k in (
                "durable_receipts",
                "reusable",
                "cacheable",
                "acceptance_verified",
            )
        )
        or manifest.get("outcome") != "completed"
        or manifest.get("evidence_mode") != "development"
        or manifest.get("git_source_before") != source
        or manifest.get("git_source_after") != source
        or not manifest.get("tool_versions")
        or step not in manifest["steps"]
        or step.get("outcome") != "completed"
        or step.get("cleanup_confirmed") is not True
        or step.get("child_returncode") != 0
        or summary.get("source") != source
        or summary.get("provenance_mode") != "development"
        or summary.get("tests") != record["counts"]["aggregate"]
        or type(summary["tests"]) is not int
        or summary["tests"] <= 0
    ):
        raise ValueError("unverified, reusable or incomplete lane")
    targets = {lane / "unit.xml": summary["junit_sha256"]}
    total = 0
    for shard in summary["shards"]:
        name = shard["name"]
        if (
            not re.fullmatch("worker-[1-9][0-9]*|serial", name)
            or type(shard["count"]) is not int
            or shard["count"] < 0
        ):
            raise ValueError("invalid shard")
        folder = lane / "unit-workers" / name
        total += shard["count"]
        targets[folder / "unit.xml"] = shard["junit_sha256"]
        targets[folder / "unit.phases.jsonl"] = shard["phases_sha256"]
    if total != summary["tests"] or len(targets) != 1 + 2 * len(summary["shards"]):
        raise ValueError("inconsistent shard totals")
    for path, digest in targets.items():
        if hashes[path.relative_to(group).as_posix()] != digest or not re.fullmatch(
            "[0-9a-f]{64}", digest
        ):
            raise ValueError("inconsistent report seal")
    locks = git(repository, "ls-tree", commit, "--", "pyproject.toml", "uv.lock")
    if not locks:
        raise ValueError("missing source locks")
    return dict(
        source=source,
        seal=file_sha256(seal),
        manifest=hashes["unit-native/manifest.json"],
        summary=hashes["unit-native/unit-workers/summary.json"],
        tests=total,
        shards=len(summary["shards"]),
        toolchain=hashlib.sha256(
            json.dumps(manifest["tool_versions"], sort_keys=True).encode()
        ).hexdigest(),
        pins=locks,
        status="completed",
        duration=step["elapsed_seconds"],
    ), targets


def report_references(
    repository: Path,
    targets: set[Path],
    intent: Path,
    historical: dict[Path, str] | None = None,
) -> set[Path]:
    """Protect path aliases and external consumers of a specific unit lane."""
    groups = {
        next(p for p in path.parents if p.name == "unit-native").parent
        for path in targets
    }
    names = {os.fsencode(p.name): p for p in groups}
    held: set[Path] = set()

    def failure(error: OSError) -> None:
        raise error

    roots = [
        repository / "results",
        repository.with_name("number-compiler-run-archive"),
        repository.with_name("number-compiler-local-evidence"),
    ]
    pattern = re.compile(rb"quality-[a-f0-9]{9}[/\\]+unit-native\b")
    for root in roots:
        if root.resolve(strict=True) != root:
            raise ValueError("linked inventory root")
        for directory, dirs, files in os.walk(root, onerror=failure, followlinks=False):
            parent = Path(directory)
            for name in dirs + files:
                path = parent / name
                info = path.lstat()
                if stat.S_ISLNK(info.st_mode):
                    dest = path.resolve(strict=False)
                    if dest not in roots and not any(
                        dest.is_relative_to(x) or x.is_relative_to(dest) for x in roots
                    ):
                        continue
                    for g in groups:
                        if dest.is_relative_to(g / "unit-native") or (
                            g / "unit-native"
                        ).is_relative_to(dest):
                            held.add(g)
                elif (
                    stat.S_ISREG(info.st_mode)
                    and path != intent
                    and path not in targets
                    and info.st_size
                ):
                    local = next(
                        (p for p in path.parents if os.fsencode(p.name) in names), None
                    )
                    if local in groups and (
                        path == local / "integration_scoped.json"
                        or path.is_relative_to(local / "unit-native")
                    ):
                        continue
                    with os.fdopen(
                        os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb"
                    ) as f:
                        opened = os.fstat(f.fileno())
                        expected = historical.get(path) if historical else None
                        digest = hashlib.sha256() if expected else None
                        matches: set[Path] = set()
                        prev = b""
                        while block := f.read(1024**2):
                            if digest is not None:
                                digest.update(block)
                            data = prev + block
                            if b"quality-" in data:
                                for m in pattern.finditer(data):
                                    hit = names.get(m.group()[:17])
                                    if hit:
                                        matches.add(hit)
                            prev = data[-64:]
                        after = os.fstat(f.fileno())
                        try:
                            visible = checked(path) if expected else info
                            stable = (
                                os.path.samestat(info, opened)
                                and os.path.samestat(after, visible)
                                and (
                                    opened.st_size,
                                    opened.st_mtime_ns,
                                    opened.st_ctime_ns,
                                )
                                == (after.st_size, after.st_mtime_ns, after.st_ctime_ns)
                            )
                        except (OSError, ValueError):
                            stable = False
                        if digest is not None and (
                            digest.hexdigest() != expected or not stable
                        ):
                            held.update(groups)
                        elif digest is None:
                            held.update(matches)
    return {p for p in targets if any(p.is_relative_to(g) for g in held)}


def main() -> None:
    import argparse

    from devtools.maintenance.retirement_batch import retire
    from devtools.paths import repository_root

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--apply")
    args = parser.parse_args()
    repo = repository_root().resolve(strict=True)
    scope = repo.with_name("number-compiler-run-archive") / "retired/scanner-acceptance"
    out = repo.with_name("number-compiler-local-evidence")
    path = Path(args.receipt).absolute()
    if path.parent != out or not re.fullmatch(r"reports-[0-9a-f]{12}\.json", path.name):
        raise ValueError(
            "expected a new reports-<12 hex digits>.json in local evidence"
        )
    groups = sorted(
        g
        for g in scope.iterdir()
        if re.fullmatch("quality-[0-9a-f]{9}", g.name)
        and (g / "unit-native/unit.xml").is_file()
    )
    result = retire(
        scope,
        path,
        lambda g: report_group(repo, g),
        groups,
        lambda targets: report_references(repo, targets, path.with_suffix(".intent")),
        apply=args.apply,
    )
    print(
        json.dumps(
            {key: value for key, value in result.items() if key != "removed"},
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
