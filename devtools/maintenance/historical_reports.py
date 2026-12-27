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


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(("git", *args), cwd=root, text=True).strip()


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


def report_references(repository: Path, targets: set[Path], intent: Path) -> set[Path]:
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
                        prev = b""
                        while block := f.read(1024**2):
                            data = prev + block
                            if b"quality-" in data:
                                for m in pattern.finditer(data):
                                    hit = names.get(m.group()[:17])
                                    if hit:
                                        held.add(hit)
                            prev = data[-64:]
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
