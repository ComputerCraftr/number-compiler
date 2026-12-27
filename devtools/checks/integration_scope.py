"""Classify ordinary integration. Never issue or inherit release authority."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from collections.abc import Mapping
from pathlib import Path

from devtools.checks.durable_receipts import require_durable_receipt_root
from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.release_lane_evidence import lane_step as _step
from devtools.checks.shard_candidates import document_change
from devtools.checks.test_run_evidence import file_sha256
from devtools.git_source import GitSource, git_source
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

_PATH = re.compile(
    r"proofs/isabelle/(?:[A-Za-z0-9_-]+/)+(?:ROOT|[A-Za-z][A-Za-z0-9_]*\.thy)"
)
_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
_EXPORT = re.compile(
    r"(?i)\b(?:export\w*|generate_file|code_printing|ML_file|external_file)\b|\b\w+_Export\b"
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ("git", "--no-replace-objects", "-C", str(repo), *args), timeout=10
    ).decode()


def proof_paths(rows: str) -> list[tuple[str, str]]:
    """Require regular-to-regular edits or same-directory theory renames."""
    parts = rows.split("\0")
    _require(parts.pop() == "" and bool(parts), "empty or malformed diff")
    pairs: list[tuple[str, str]] = []
    while parts:
        meta = parts.pop(0).split()
        _require(len(meta) == 5 and meta[:2] == [":100644", "100644"], "unmapped mode")
        renamed = bool(re.fullmatch(r"R[0-9]{3}", meta[-1]))
        _require(
            (renamed or meta[-1] == "M") and len(parts) > int(renamed), "unmapped edit"
        )
        old = parts.pop(0)
        new = parts.pop(0) if renamed else old
        _require(
            all(_PATH.fullmatch(p) for p in (old, new))
            and Path(old).parent == Path(new).parent
            and Path(old).suffix == Path(new).suffix,
            "outside proof scope",
        )
        pairs.append((old, new))
    return pairs


def rename_map(before: str, after: str, names: dict[str, str]) -> None:
    """Check a consistent bijective identifier substitution across the diff."""
    _require(not _EXPORT.search(before + "\n" + after), "export-sensitive input")
    _require(
        _IDENTIFIER.split(before) == _IDENTIFIER.split(after), "non-identifier change"
    )
    for left, right in zip(
        _IDENTIFIER.findall(before), _IDENTIFIER.findall(after), strict=True
    ):
        if left != right:
            _require(
                "_" in left
                and "_" in right
                and left.partition("_")[0] == right.partition("_")[0],
                "unrelated identifier change",
            )
        _require(names.setdefault(left, right) == right, "inconsistent rename")


def proof_owners(repo: Path, base: str, source: GitSource) -> set[str]:
    root = repo / "proofs/isabelle"
    declared, _roots, _args = select_proof_sessions(root, ())
    owners = {
        str(Path("proofs/isabelle") / s.directory / (t + ".thy")): s.name
        for s in declared
        for t in s.theories
    }
    diff = _git(
        repo,
        "diff-tree",
        "-r",
        "--no-commit-id",
        "--raw",
        "--no-ext-diff",
        "--find-renames",
        "-z",
        base,
        source.commit,
    )
    names: dict[str, str] = {}
    sessions: set[str] = set()
    roots: set[tuple[str, str]] = set()
    renames: dict[str, str] = {}
    for old, new in proof_paths(diff):
        before = _git(repo, "show", base + ":" + old)
        after = _git(repo, "show", source.commit + ":" + new)
        if new.endswith("/ROOT"):
            roots.add((before, after))
        else:
            _require(new in owners, "unregistered theory")
            sessions.add(owners[new])
            rename_map(before, after, names)
            if old != new:
                renames[Path(old).stem] = Path(new).stem
    _require(
        bool(sessions) and len(set(names.values())) == len(names),
        "ambiguous proof edits",
    )
    for before, after in roots:
        _require(
            _IDENTIFIER.sub(lambda m: renames.get(m[0], m[0]), before) == after,
            "ROOT changes beyond theory names",
        )
    return sessions


def _completed(row: Mapping[str, object], source: GitSource) -> None:
    _require(
        row["outcome"] == "completed"
        and row["child_returncode"] == 0
        and row["cleanup_confirmed"] is True
        and row["git_source_before"] == row["git_source_after"] == source.as_dict(),
        "unclean execution",
    )


def check(
    repo: Path, base: str, policy: Path, proof: Path | None, fresh: Path | None
) -> dict[str, object]:
    """Reconcile local runner evidence for the checked-out clean child only."""
    from devtools.checks.main_landing import landing_identity

    source = git_source(repo)
    incoming = landing_identity(repo, source.commit, base)
    _require(
        not source.dirty
        and bool(re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", base))
        and _git(repo, "rev-list", "-1", "--parents", source.commit).split()
        == [source.commit, base],
        "expected direct clean child",
    )
    documents = document_change(repo, base, source.commit)
    if documents:
        _require(
            not _git(
                repo,
                "diff",
                "--name-only",
                base,
                source.commit,
                "--",
                "docs/catalog.toml",
            ),
            "catalog changes require separate review",
        )
    owners: set[str] = set() if documents else proof_owners(repo, base, source)
    directories = [policy]
    if owners:
        if proof is None or fresh is None:
            raise ValueError("missing owner or freshness receipt")
        directories.extend((proof, fresh))
    paths = [
        require_durable_receipt_root(p, repo) / "manifest.json" for p in directories
    ]
    digests = [file_sha256(p) for p in paths]
    manifests = [json.loads(p.read_bytes()) for p in paths]
    for m in manifests:
        _require(
            m["git_source_before"] == m["git_source_after"] == source.as_dict(),
            "wrong revision",
        )
    quality = manifests[0]
    for path, manifest, steps in zip(
        paths,
        manifests,
        [("quality-independent", "policy"), ("proofs",), ("proof-cache-preflight",)][
            : len(paths)
        ],
        strict=True,
    ):
        for name in steps:
            row = _step(manifest, name)
            _completed(row, source)
            _require(
                json.loads(path.with_name(name + ".json").read_bytes()) == row,
                "changed step",
            )
            log = path.with_name(name + ".log")
            if "log_complete" in row:
                _require(row.get("log_complete") is True, "incomplete log stream")
            if row.get("log_omitted") is True:
                _require(
                    row.get("log_complete") is True
                    and row.get("output_bytes") == 0
                    and row.get("log_sha256") == hashlib.sha256(b"").hexdigest()
                    and not log.exists()
                    and not log.is_symlink(),
                    "invalid empty log receipt",
                )
            else:
                _require(
                    not log.is_symlink() and log.stat().st_size == row["output_bytes"],
                    "changed log",
                )
    for name in ("quality-independent", "policy"):
        row = _step(quality, name)
        expected_log = (
            hashlib.sha256(b"").hexdigest()
            if row.get("log_omitted") is True
            else file_sha256(policy / (name + ".log"))
        )
        _require(row["promoted_log_sha256"] == expected_log, "changed policy log")
    independent = _step(quality, "quality-independent")
    _require(
        is_object_list(independent["checks"])
        and {"docs", "proof-index"} <= set(independent["checks"])
        and independent["proof_index_summary_sha256"]
        == file_sha256(policy / "proof-index-summary.json")
        and _step(quality, "quality-worker-outcomes")["outcome"] == "validated",
        "missing policy checks",
    )
    if owners:
        accepted, current = manifests[1:]
        _require(
            current["outcome"] == "completed"
            and current["git_identity_unchanged"] is True,
            "failed freshness",
        )
        freshness = _step(current, "proof-cache-freshness")
        _require(
            freshness["outcome"] == "up_to_date"
            and freshness["needs_build"] == []
            and is_object_list(freshness["selected_root_sessions"])
            and owners <= set(freshness["selected_root_sessions"]),
            "stale or uncovered proof",
        )
        _require(
            accepted["acceptance_verified"] is True
            and accepted["outcome"] == "completed"
            and accepted["git_identity_unchanged"] is True,
            "missing proof acceptance",
        )
        build = _step(accepted, "proofs")
        watch = string_keyed_mapping(build["session_watchdog"])
        if (
            not watch
            or not is_object_list(watch["finished_sessions"])
            or not is_object_list(build["selected_root_sessions"])
        ):
            raise ValueError("missing proof inventory")
        _require(
            set(build["selected_root_sessions"]) == owners
            and set(watch["finished_sessions"]) >= owners
            and watch["limit_seconds"] == 300
            and not any(
                watch[k]
                for k in (
                    "failed_sessions",
                    "cancelled_sessions",
                    "active_sessions",
                    "timed_out_session",
                )
            ),
            "unverified proof owner",
        )
    _require(
        source == git_source(repo) and digests == [file_sha256(p) for p in paths],
        "inputs changed",
    )
    return dict(
        tier="integration_scoped",
        incoming=incoming,
        release_certified=False,
        source=source.as_dict(),
        base=base,
        scope="documents" if documents else "proof-rename",
        sessions=sorted(owners),
        manifest_sha256=digests,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    for name in ("policy", "proof", "fresh"):
        parser.add_argument("--" + name, type=Path, required=name == "policy")
    args = parser.parse_args()
    print(
        json.dumps(
            check(Path.cwd(), args.base, args.policy, args.proof, args.fresh),
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
