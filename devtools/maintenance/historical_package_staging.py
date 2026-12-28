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
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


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


def venv_referenced(
    repo: Path, scope: Path, plans: dict[str, Any], intent: Path
) -> set[str]:
    """Find path-specific consumers and aliases without traversing directory links."""
    blocked: set[str] = set()
    target = scope / "environment"
    if "environment" not in plans:
        return blocked
    auth = plans["environment"]
    run = scope.parents[3]
    kind = scope.parents[2].name
    allowed = {
        run / "manifest.json": auth["manifest_sha256"],
        run / (kind + ".json"): auth["package_receipt_sha256"],
        scope.parent / "verification.json": auth["verification_sha256"],
    }
    needles = {os.fsencode(str(target)), os.fsencode(str(target.relative_to(repo)))}
    longest = max(map(len, needles))

    def fail(error: OSError) -> None:
        raise error

    for root in (
        repo / "results",
        repo.with_name("number-compiler-run-archive"),
        repo.with_name("number-compiler-local-evidence"),
    ):
        require(root.resolve(strict=True) == root, "linked reference store")
        for folder, dirs, files in os.walk(root, onerror=fail, followlinks=False):
            parent = Path(folder)
            dirs[:] = [name for name in dirs if parent / name != target]
            for name in dirs + files:
                path = parent / name
                if path == intent:
                    continue
                info = path.lstat()
                if stat.S_ISLNK(info.st_mode):
                    dest = path.resolve(strict=False)
                    if dest.is_relative_to(target) or target.is_relative_to(dest):
                        blocked.add("environment")
                    continue
                if not stat.S_ISREG(info.st_mode) or not info.st_size:
                    continue
                with os.fdopen(
                    os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb"
                ) as stream:
                    previous = b""
                    while block := stream.read(1024**2):
                        data = previous + block
                        if any(needle in data for needle in needles):
                            if (
                                path not in allowed
                                or file_sha256(path) != allowed[path]
                            ):
                                blocked.add("environment")
                            break
                        previous = data[-longest:]
    return blocked


def historical_venv_records(
    repo: Path, stage: Path, auth: dict[str, Any]
) -> dict[str, str]:
    """Bind only output records that cannot be consumers of the environment."""
    import json

    package = stage.parent.parent
    run = stage.parents[4]
    kind = stage.parents[3].name
    verification = package / "verification.json"
    stdout = stage.parents[3] / "stdout.log"
    combined = run / (kind + ".log")
    survey = (
        repo.with_name("number-compiler-run-archive")
        / "results/evidence-cleanup-review/payload-survey-1798374866.json"
    )
    result: dict[str, str] = {}
    try:
        if (
            checked(stdout).st_size > 16 * 1024 * 1024
            or checked(combined).st_size > 16 * 1024 * 1024
        ):
            raise ValueError("historical output too large")
        out_bytes = stdout.read_bytes()
        log_bytes = combined.read_bytes()
        out_hash = hashlib.sha256(out_bytes).hexdigest()
        log_hash = hashlib.sha256(log_bytes).hexdigest()
        verified = read(verification)
        needles = (os.fsencode(str(stage)), os.fsencode(str(stage.relative_to(repo))))
        if (
            json.loads(out_bytes) == verified
            and log_bytes.endswith(out_bytes)
            and not any(n in log_bytes[: -len(out_bytes)] for n in needles)
            and file_sha256(stdout) == out_hash
            and file_sha256(combined) == log_hash
        ):
            result[str(stdout)] = out_hash
            result[str(combined)] = log_hash
    except (OSError, ValueError, TypeError, UnicodeError):
        pass
    try:
        if checked(survey).st_size > 16 * 1024 * 1024:
            raise ValueError("historical survey too large")
        raw = survey.read_bytes()
        survey_hash = hashlib.sha256(raw).hexdigest()
        data: object = json.loads(raw)
        if not is_object_list_instance(data):
            raise ValueError("invalid historical survey")
        relative = str(stage.relative_to(repo))
        matches = [
            row
            for item in data
            if (row := string_keyed_mapping(item)) is not None
            and row.get("target")
            == relative + "/lib/python3.14/site-packages/number_compiler"
        ]
        if (
            len(matches) == 1
            and raw.count(os.fsencode(relative)) == 1
            and matches[0].get("historical") is True
            and matches[0].get("root") is False
            and matches[0].get("wheel_ok") is True
            and matches[0].get("git") == auth["source"]
            and file_sha256(survey) == survey_hash
        ):
            result[str(survey)] = survey_hash
    except (OSError, ValueError, TypeError, UnicodeError):
        pass
    return result


def grouped_venv_references(
    repo: Path, scope: Path, plans: dict[str, Any], intent: Path
) -> set[str]:
    """Scan the known stores once for all reviewed targets and aliases."""
    targets = {key: scope / key for key in plans}
    needles = {
        key: (os.fsencode(str(path)), os.fsencode(str(path.relative_to(repo))))
        for key, path in targets.items()
    }
    longest = max(
        (len(needle) for values in needles.values() for needle in values), default=1
    )
    allowed: dict[str, dict[Path, str]] = {}
    run_roots: dict[str, Path] = {}
    contextual: dict[str, tuple[bytes, bytes]] = {}
    for key, path in targets.items():
        auth = plans[key]
        installed = path.parent
        run = installed.parents[3]
        kind = installed.parents[2].name
        run_roots[key] = run
        contextual[key] = (
            os.fsencode(str(path.relative_to(run))),
            b"environment/bin/python",
        )
        allowed[key] = {
            run / "manifest.json": auth["manifest_sha256"],
            run / (kind + ".json"): auth["package_receipt_sha256"],
            installed.parent / "verification.json": auth["verification_sha256"],
        }
    blocked: set[str] = set()

    def fail(error: OSError) -> None:
        raise error

    for root in (
        repo / "results",
        repo.with_name("number-compiler-run-archive"),
        repo.with_name("number-compiler-local-evidence"),
    ):
        require(root.resolve(strict=True) == root, "linked reference store")
        for folder, dirs, files in os.walk(root, onerror=fail, followlinks=False):
            parent = Path(folder)
            dirs[:] = [name for name in dirs if parent / name not in targets.values()]
            for name in dirs + files:
                path = parent / name
                if path == intent:
                    continue
                info = path.lstat()
                if stat.S_ISLNK(info.st_mode):
                    dest = path.resolve(strict=False)
                    blocked.update(
                        key
                        for key, target in targets.items()
                        if dest.is_relative_to(target) or target.is_relative_to(dest)
                    )
                    continue
                if not stat.S_ISREG(info.st_mode) or not info.st_size:
                    continue
                with os.fdopen(
                    os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb"
                ) as stream:
                    previous = b""
                    while block := stream.read(1024**2):
                        data = previous + block
                        for key, values in needles.items():
                            if key not in blocked and any(
                                value in data for value in values
                            ):
                                expected = allowed[key].get(path)
                                if expected is None:
                                    expected = (
                                        plans[key]
                                        .get("historical_records", {})
                                        .get(str(path))
                                    )
                                if expected is None or file_sha256(path) != expected:
                                    blocked.add(key)
                        previous = data[-longest:]
    return blocked


def active_targets(plans: dict[str, Any], active: tuple[str, ...]) -> set[str]:
    result: set[str] = set()
    for value in active:
        path = Path(value)
        result.update(
            key
            for key in plans
            if path.is_relative_to(key) or Path(key).is_relative_to(path)
        )
    return result


def open_parent(scope_fd: int, relative: str) -> int:
    """Open every reviewed ancestor without following a substituted link."""
    parts = Path(relative).parts
    require(
        bool(parts) and all(part not in (".", "..") for part in parts),
        "invalid target path",
    )
    fd = os.dup(scope_fd)
    try:
        for part in parts[:-1]:
            next_fd = os.open(
                part, os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY, dir_fd=fd
            )
            os.close(fd)
            fd = next_fd
        return fd
    except BaseException:
        os.close(fd)
        raise


def inventory(repo: Path, scope: Path, kind: str = "train") -> dict[str, Any]:
    plans: dict[str, Any] = {}
    held: dict[str, str] = {}
    if kind == "train":
        candidates = sorted(scope.glob("train-*"))
    elif kind == "venv-group":
        candidates = sorted(
            scope.glob(
                "number-compiler-python-*/package-*/checks/package_release/installed/environment"
            )
        )
    else:
        candidates = [scope / "environment"]
    for stage in candidates:
        try:
            key = str(stage.relative_to(scope))
            plans[key] = review_target(
                repo,
                stage.parent if kind == "venv-group" else scope,
                stage,
                "venv" if kind == "venv-group" else kind,
            )
        except (
            ValueError,
            KeyError,
            TypeError,
            OSError,
            subprocess.CalledProcessError,
        ) as exc:
            held[str(stage.relative_to(scope))] = str(exc)[:150]
    return dict(
        plans=plans,
        held=held,
        scope=str(scope),
        kind=kind,
        schema=1,
        valid_acceptance=False,
    )


def review_target(repo: Path, scope: Path, stage: Path, kind: str) -> dict[str, Any]:
    if kind == "train":
        return review(repo, scope, stage)
    require(kind == "venv", "unknown target kind")
    from devtools.maintenance.historical_venv_staging import review as review_venv

    auth = review_venv(repo, scope, stage)
    auth["historical_records"] = historical_venv_records(repo, stage, auth)
    return auth


def run_batch(
    repo: Path,
    scope: Path,
    receipt: Path,
    apply: str | None = None,
    *,
    kind: str = "train",
) -> dict[str, Any]:
    import shutil

    from devtools.maintenance.retirement_batch import sync_directory, write_batch_record

    require(kind in ("train", "venv", "venv-group"), "unknown target kind")
    if kind == "venv-group":
        require(scope == repo / "results/runs", "invalid venv group scope")
    if kind == "venv":
        require(
            scope.is_relative_to(repo / "results/runs") and scope.name == "installed",
            "invalid venv scope",
        )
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
            write_batch_record(intent, inventory(repo, scope, kind))
        doc = read(intent)
        digest = file_sha256(intent)
        require(
            doc["scope"] == str(scope)
            and doc.get("kind", "train") == kind
            and (apply is None or apply == digest),
            "wrong intent",
        )
        plans = doc["plans"]
        if kind == "train":
            blocked = referenced(repo, scope, plans, intent)
        elif kind == "venv-group":
            blocked = grouped_venv_references(repo, scope, plans, intent)
        else:
            blocked = venv_referenced(repo, scope, plans, intent)
        active = paths_in_use(scope, held_directory=(fd, scope))
        require("" not in active, "active staging store")
        blocked.update(
            active_targets(plans, active)
            if kind == "venv-group"
            else (Path(x).parts[0] for x in active)
        )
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
                (
                    re.fullmatch(r"train-[0-9a-f]{9}-(native|pure)-[0-9]+", k)
                    is not None
                    if kind == "train"
                    else (
                        k == "environment"
                        if kind == "venv"
                        else re.fullmatch(
                            r"number-compiler-python-[0-9a-f]{8}-(?:[a-z0-9]{8}|[0-9]{8}T[0-9]{6}Z)/package-(?:native|pure)/checks/package_release/installed/environment",
                            k,
                        )
                        is not None
                    )
                ),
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
                require(
                    review_target(
                        repo,
                        stage.parent if kind == "venv-group" else scope,
                        stage,
                        "venv" if kind == "venv-group" else kind,
                    )
                    == a,
                    "staging changed",
                )
            except (
                ValueError,
                KeyError,
                OSError,
                TypeError,
                subprocess.CalledProcessError,
            ) as exc:
                state["held"][k] = str(exc)[:140]
                continue
            if n % 8 == 0 or kind == "venv-group":
                current = paths_in_use(scope, held_directory=(fd, scope))
                require("" not in current, "staging store entered during retirement")
                blocked.update(
                    active_targets(plans, current)
                    if kind == "venv-group"
                    else (Path(path).parts[0] for path in current)
                )
                if k in blocked:
                    state["held"][k] = "became active"
                    continue
            state["index"] = n
            write_batch_record(cursor, state)
            parent_fd = open_parent(fd, k)
            try:
                name = Path(k).name
                i = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
                require(
                    [i.st_dev, i.st_ino] == a["identity"] and stat.S_ISDIR(i.st_mode),
                    "changed stage",
                )
                shutil.rmtree(name, dir_fd=parent_fd)
                os.fsync(parent_fd)
            finally:
                os.close(parent_fd)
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
    parser.add_argument(
        "--kind", choices=("train", "venv", "venv-group"), default="train"
    )
    parser.add_argument("--scope", type=Path)
    args = parser.parse_args()
    repo = repository_root().resolve(strict=True)
    scope = (
        args.scope.absolute()
        if args.scope is not None
        else Path.home() / "Library/Caches/number-compiler"
    )
    require(
        args.kind in ("venv", "venv-group") or args.scope is None,
        "train scope is fixed",
    )
    receipt = Path(args.receipt).absolute()
    require(
        receipt.parent == repo.with_name("number-compiler-local-evidence")
        and re.fullmatch(r"(?:staging|venv)-[0-9a-f]{9,12}\.json", receipt.name)
        is not None,
        "invalid staging receipt",
    )
    result = run_batch(repo, scope, receipt, args.apply, kind=args.kind)
    print(
        json.dumps(
            {k: v for k, v in result.items() if k not in ("removed", "held")},
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
