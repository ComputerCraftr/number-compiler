"""Retire sealed private development staging in one batch."""

from __future__ import annotations

import base64
import csv
import fcntl
import hashlib
import json
import os
import re
import stat
import subprocess
import time
from pathlib import Path
from typing import Any

from devtools.checks.test_run_evidence import file_sha256
from devtools.maintenance.historical_reports import checked, git, read
from devtools.maintenance.process_usage import paths_in_use


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def certify(repo: Path, stage: Path) -> tuple[dict[str, Any], dict[str, list[int]]]:
    match = re.fullmatch(r"train-([a-f0-9]{9})-(native|pure)-[0-9]+", stage.name)
    if not match:
        raise ValueError("unregistered name")
    token, kind = match.groups()
    owner = (
        repo.with_name("number-compiler-run-archive")
        / "retired/scanner-acceptance"
        / ("quality-" + token)
    )
    original = owner / kind
    seal = read(owner / "integration_scoped.json")
    data = read(original / "build.json")
    source = data["source"]
    commit = source["git_commit"]
    require(
        seal.get("release_certified") is False
        and seal["tier"] == "integration_scoped"
        and seal["source"] == source
        and not source["git_dirty"]
        and re.fullmatch("[0-9a-f]{40}", commit) is not None
        and commit[:9] == token
        and seal["incoming"]["candidate"] == commit,
        "unverified development source",
    )
    git(repo, "merge-base", "--is-ancestor", commit, "refs/heads/main")
    pins = git(repo, "ls-tree", commit, "--", "pyproject.toml", "uv.lock")
    require(
        bool(pins) and git(repo, "rev-parse", commit + "^{tree}") == source["git_tree"],
        "source tree unavailable",
    )
    require(
        data["argv"][-2:] == ["--output-dir", str(stage)]
        and "devtools.checks.package_release" in data["argv"]
        and data["run"]["cleanup_confirmed"] is True
        and data["run"]["outcome"] == "completed",
        "unverified launcher",
    )

    pkg = stage / "checks/package_release"
    env = pkg / "installed/environment"
    require(
        stage.resolve(strict=True) == stage and env.resolve(strict=True) == env,
        "linked staging ancestor",
    )
    v = read(pkg / "verification.json")
    m = read(stage / "manifest.json")
    require(
        m["outcome"] == "completed"
        and m["git_source_before"] == m["git_source_after"] == source
        and m["evidence_mode"] == "development"
        and all(
            m[k] is False
            for k in (
                "cacheable",
                "durable_receipts",
                "acceptance_verified",
                "reusable",
            )
        ),
        "live or incomplete",
    )
    wheel = pkg / v["wheel"]
    require(
        wheel.parent == pkg
        and wheel.name.startswith("number_compiler-")
        and wheel.suffix == ".whl"
        and v["installed_python"] == str(env / "bin/python"),
        "unbound artifact",
    )
    allowed = {
        stage / "manifest.json",
        pkg / "verification.json",
        wheel,
        stage / "stdout.log",
    }
    for item in (
        stage / "manifest.json",
        pkg / "verification.json",
        wheel,
        original / "build.json",
    ):
        checked(item)
        checked(original / item.name)
        require(
            file_sha256(item)
            == file_sha256(original / item.name)
            == seal["hashes"][kind + "/" + item.name],
            "archive disagreement",
        )
    require(file_sha256(wheel) == v["wheel_sha256"], "wheel digest")
    (site,) = tuple(env.glob("lib/python*/site-packages"))
    (record,) = tuple(site.glob("number_compiler-*.dist-info/RECORD"))
    checked(record)
    with record.open(newline="") as f:
        for entry, sha, size in csv.reader(f):
            p = Path(os.path.abspath(site / entry))
            require(
                p.is_relative_to(site) or p == env / "bin/number-compiler",
                "outside environment",
            )
            i = checked(p)
            if p != record:
                encoded = (
                    base64.urlsafe_b64encode(bytes.fromhex(file_sha256(p)))
                    .decode()
                    .rstrip("=")
                )
                require(
                    sha == "sha256=" + encoded and i.st_size == int(size),
                    "changed installed content",
                )
            allowed.add(p)
    for n in ("activate", "activate.csh", "activate.fish", "Activate.ps1"):
        allowed.add(env / "bin" / n)
    allowed.update({env / ".gitignore", env / "pyvenv.cfg"})

    rows: dict[str, list[int]] = {}

    def fail(error: OSError) -> None:
        raise error

    for current, dirs, files in os.walk(stage, onerror=fail, followlinks=False):
        for p in [Path(current) / n for n in dirs + files] + (
            [stage] if Path(current) == stage else []
        ):
            info = p.lstat()
            require(info.st_uid == os.getuid(), "unowned staging")
            if stat.S_ISLNK(info.st_mode):
                require(
                    info.st_nlink == 1
                    and p.parent == env / "bin"
                    and re.fullmatch(r"python[0-9.]*", p.name) is not None,
                    "foreign link",
                )
            elif not stat.S_ISDIR(info.st_mode):
                require(
                    stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and p in allowed,
                    "unexpected installed file",
                )
            rows[str(p.relative_to(stage))] = [
                info.st_dev,
                info.st_ino,
                info.st_mode,
                info.st_uid,
                info.st_nlink,
                info.st_size,
                info.st_mtime_ns,
                info.st_ctime_ns,
                info.st_blocks * 512,
            ]
    return dict(
        source=source,
        locks=pins,
        manifest=file_sha256(stage / "manifest.json"),
        seal=file_sha256(owner / "integration_scoped.json"),
        wheel=v["wheel_sha256"],
        record=file_sha256(record),
        entries=len(rows),
        allocated=sum(i[-1] for i in rows.values()),
        logical=sum(i[5] for i in rows.values() if stat.S_ISREG(i[2])),
    ), rows


def review(repo: Path, scope: Path, stage: Path) -> dict[str, Any]:
    require(
        stage.parent == scope and stage.resolve(strict=True) == stage, "linked root"
    )
    auth, rows = certify(repo, stage)
    auth["digest"] = hashlib.sha256(
        json.dumps(rows, sort_keys=True).encode()
    ).hexdigest()
    auth["identity"] = rows["."][:2]
    return auth


def referenced(
    repo: Path, scope: Path, plans: dict[str, Any], intent: Path
) -> set[str]:
    known = {os.fsencode(k): k for k in plans}
    blocked: set[str] = set()

    def fail(error: OSError) -> None:
        raise error

    pattern = re.compile(rb"train-[0-9a-f]{9}-(?:native|pure)-[0-9]+")
    for root in (
        repo / "results",
        repo.with_name("number-compiler-run-archive"),
        repo.with_name("number-compiler-local-evidence"),
        scope,
    ):
        require(root.resolve(strict=True) == root, "linked store")
        for folder, dirs, files in os.walk(root, onerror=fail, followlinks=False):
            parent = Path(folder)
            if parent == scope:
                dirs[:] = [d for d in dirs if d not in plans]
            for child in dirs + files:
                p = parent / child
                if p == intent:
                    continue
                try:
                    i = p.lstat()
                except FileNotFoundError:
                    continue
                if stat.S_ISLNK(i.st_mode):
                    dest = p.resolve(strict=False)
                    if dest.is_relative_to(scope):
                        parts = dest.relative_to(scope).parts
                        if not parts:
                            blocked.update(plans)
                        elif parts[0] in plans:
                            blocked.add(parts[0])
                    elif scope.is_relative_to(dest):
                        blocked.update(plans)
                if not stat.S_ISREG(i.st_mode) or not i.st_size:
                    continue
                with os.fdopen(os.open(p, os.O_RDONLY | os.O_NOFOLLOW), "rb") as f:
                    prev = b""
                    while block := f.read(1024**2):
                        data = prev + block
                        if b"train-" in data:
                            for match in pattern.finditer(data):
                                name = known.get(match.group())
                                if name and not historical_metadata(
                                    repo, p, name, plans[name]
                                ):
                                    blocked.add(name)
                        prev = data[-96:]
    return blocked


def historical_metadata(
    repo: Path, p: Path, name: str, authority: dict[str, Any]
) -> bool:
    _, token, _, _ = name.split("-")
    group = (
        repo.with_name("number-compiler-run-archive")
        / "retired/scanner-acceptance"
        / ("quality-" + token)
    )
    if (
        p
        == repo.with_name("number-compiler-local-evidence")
        / "archive-wheel-screen-20261227/present-interpreters.json"
    ):
        return (
            file_sha256(p)
            == "64d53fea9a706a1b8607dde4645e7d46b70a59648e37812dab62e45b0fa30b24"
        )
    if not p.is_relative_to(group):
        return False
    seal = group / "integration_scoped.json"
    if file_sha256(seal) != authority["seal"]:
        return False
    return bool(
        read(seal)["hashes"].get(p.relative_to(group).as_posix()) == file_sha256(p)
    )


def inventory(repo: Path, scope: Path) -> dict[str, Any]:
    plans: dict[str, Any] = {}
    held: dict[str, str] = {}
    for stage in sorted(scope.glob("train-*")):
        try:
            plans[stage.name] = review(repo, scope, stage)
        except (
            ValueError,
            KeyError,
            TypeError,
            OSError,
            subprocess.CalledProcessError,
        ) as exc:
            held[stage.name] = str(exc)[:150]
    return dict(
        plans=plans, held=held, scope=str(scope), schema=1, valid_acceptance=False
    )


def run_batch(
    repo: Path, scope: Path, receipt: Path, apply: str | None = None
) -> dict[str, Any]:
    import shutil

    from devtools.maintenance.retirement_batch import sync_directory, write_batch_record

    intent = receipt.with_suffix(".intent")
    cursor = receipt.with_suffix(".progress")
    require(
        scope.resolve(strict=True) == scope
        and receipt.parent.resolve(strict=True) == receipt.parent
        and not os.path.lexists(receipt),
        "invalid scope",
    )
    fd = os.open(scope, os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if apply is None:
            require(
                not os.path.lexists(intent) and not os.path.lexists(cursor),
                "pending retirement",
            )
            write_batch_record(intent, inventory(repo, scope))
        doc = read(intent)
        digest = file_sha256(intent)
        require(
            doc["scope"] == str(scope) and (apply is None or apply == digest),
            "wrong intent",
        )
        plans = doc["plans"]
        blocked = referenced(repo, scope, plans, intent)
        active = paths_in_use(scope, held_directory=(fd, scope))
        require("" not in active, "active staging store")
        blocked.update(Path(x).parts[0] for x in active)
        if apply is None:
            return dict(
                digest=digest,
                blocked=sorted(blocked.intersection(plans)),
                candidates=len(plans),
                held=len(doc["held"]),
                allocated=sum(
                    a["allocated"] for k, a in plans.items() if k not in blocked
                ),
            )
        state: dict[str, Any] = (
            read(cursor)
            if os.path.lexists(cursor)
            else dict(digest=digest, index=-1, held=doc["held"])
        )
        require(
            state["digest"] == digest and shutil.rmtree.avoids_symlink_attacks,
            "invalid checkpoint",
        )
        removed: dict[str, Any] = {}
        for n, (k, a) in enumerate(plans.items()):
            if k in state["held"]:
                continue
            require(
                re.fullmatch(r"train-[0-9a-f]{9}-(native|pure)-[0-9]+", k) is not None,
                "invalid target",
            )
            stage = scope / k
            if n <= state["index"] and not os.path.lexists(stage):
                removed[k] = a
                continue

            if k in blocked:
                state["held"][k] = "live or referenced"
                continue
            try:
                require(review(repo, scope, stage) == a, "staging changed")
            except (
                ValueError,
                KeyError,
                OSError,
                TypeError,
                subprocess.CalledProcessError,
            ) as exc:
                state["held"][k] = str(exc)[:140]
                continue
            if n % 8 == 0:
                current = paths_in_use(scope, held_directory=(fd, scope))
                require("" not in current, "staging store entered during retirement")
                blocked.update(Path(path).parts[0] for path in current)
                if k in blocked:
                    state["held"][k] = "became active"
                    continue
            state["index"] = n
            write_batch_record(cursor, state)
            i = os.stat(k, dir_fd=fd, follow_symlinks=False)
            require(
                [i.st_dev, i.st_ino] == a["identity"] and stat.S_ISDIR(i.st_mode),
                "changed stage",
            )
            shutil.rmtree(k, dir_fd=fd)
            sync_directory(scope)
            require(not os.path.lexists(stage), "residual staging")
            removed[k] = a
        result = dict(
            schema=1,
            digest=digest,
            scope=str(scope),
            held=state["held"],
            removed=removed,
            valid_acceptance=False,
            time=time.time(),
            entries=sum(a["entries"] for a in removed.values()),
            allocated=sum(a["allocated"] for a in removed.values()),
            logical=sum(a["logical"] for a in removed.values()),
            residual=0,
        )
        write_batch_record(receipt, result)
        cursor.unlink(missing_ok=True)
        intent.unlink()
        return result
    finally:
        os.close(fd)


def main() -> None:
    import argparse

    from devtools.paths import repository_root

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--apply")
    args = parser.parse_args()
    repo = repository_root().resolve(strict=True)
    scope = Path.home() / "Library/Caches/number-compiler"
    receipt = Path(args.receipt).absolute()
    require(
        receipt.parent == repo.with_name("number-compiler-local-evidence")
        and re.fullmatch(r"staging-[0-9a-f]{9,12}\.json", receipt.name) is not None,
        "invalid staging receipt",
    )
    result = run_batch(repo, scope, receipt, args.apply)
    print(
        json.dumps(
            {k: v for k, v in result.items() if k not in ("removed", "held")},
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
