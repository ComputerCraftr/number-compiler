"""Replay an independently pinned local native integration review, never a release."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path

from devtools.checks.durable_receipts import require_durable_receipt_root
from devtools.checks.test_run_evidence import file_sha256
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

_ALLOWED = re.compile(
    r"setup\.py|src/number_compiler/kernels/native_reverse/\w+\.(?:cpp|hpp)"
    r"|tests/repository/test_shared_rev10_build\.py"
    r"|tests/validation/reversal/(?:native_|test_native_)\w+\.(?:py|cpp)"
    r"|tests/validation/runtime/generic_even_h_installed\.py"
)


def _read(path: Path) -> dict[str, object]:
    row = string_keyed_mapping(json.loads(path.read_bytes()))
    if not row:
        raise ValueError("missing integration record")
    return dict(row)


def checked_paths(raw: str) -> list[str]:
    """Only ordinary additions/edits, with both native and test changes."""
    fields = raw.split("\0")
    if fields.pop() or len(fields) % 2:
        raise ValueError("invalid native diff")
    paths = fields[1::2]
    for meta, path in zip(fields[::2], paths, strict=True):
        tokens = meta.split()
        if (
            len(tokens) != 5
            or (tokens[0], tokens[1], tokens[-1])
            not in {(":000000", "100644", "A"), (":100644", "100644", "M")}
            or not _ALLOWED.fullmatch(path)
        ):
            raise ValueError("outside reviewed native scope")
    if not all(
        any(p.startswith(prefix) for p in paths) for prefix in ("src/", "tests/")
    ):
        raise ValueError("missing native change or controls")
    return paths


def verify(repo: Path, receipt: Path, digest: str, base: str, commit: str) -> None:
    """Check an existing review against a trusted digest supplied independently."""
    if not all(re.fullmatch("[0-9a-f]{40}", ref) for ref in (base, commit)):
        raise ValueError("full commit IDs required")
    from devtools.checks.main_landing import landing_identity

    incoming = landing_identity(repo, commit, base)
    root = require_durable_receipt_root(receipt.parent.parent, repo)
    if receipt.is_symlink() or file_sha256(receipt) != digest:
        raise ValueError("review digest mismatch")
    row = _read(receipt)

    def git(*args: str) -> str:
        return subprocess.check_output(
            ("git", "--no-replace-objects", "-C", str(repo), *args), timeout=10
        ).decode()

    paths = checked_paths(git("diff", "--no-renames", "--raw", "-z", base, commit))
    tree = git("rev-parse", commit + "^{tree}").strip()
    if (
        row.get("incoming") != incoming
        or row.get("tier") != "integration_scoped"
        or row.get("release_certified") is not False
        or row.get("commit") != commit
        or row.get("base") != base
        or row.get("tree") != tree
        or row.get("paths") != paths
        or git("merge-base", base, commit).strip() != base
    ):
        raise ValueError("wrong review scope or identity")
    evidence = string_keyed_mapping(row.get("evidence"))
    if not evidence:
        raise ValueError("missing evidence")
    files: dict[str, Path] = {}
    for name, expected in evidence.items():
        path = root / name
        if (
            Path(name).is_absolute()
            or not path.is_relative_to(root)
            or path != path.resolve(strict=True)
            or file_sha256(path) != expected
        ):
            raise ValueError("unbound review artifact")
        files[name] = path

    def one(suffix: str) -> Path:
        (result,) = [p for key, p in files.items() if key.endswith("/" + suffix)]
        return result

    for item in ("policy.json", "report.json", "mypy", "compile-links.txt"):
        one(item)
    for lane in ("focused", "binding", "unit-native", "native-quality"):
        one(lane + "/manifest.json")
        if lane != "native-quality":
            one(lane + "/unit.xml")
            one(lane + "/unit.json")
    manifests = [p for p in files.values() if p.name == "manifest.json"]
    if len(manifests) != 6:
        raise ValueError("incomplete lane inventory")
    for manifest in manifests:
        record = _read(manifest)
        source = string_keyed_mapping(record.get("git_source_before"))
        if (
            not source
            or source.get("git_commit") != commit
            or source.get("git_tree") != tree
            or source.get("git_dirty") is not False
            or source != record.get("git_source_after")
            or record.get("outcome") != "completed"
        ):
            raise ValueError("inconsistent source evidence")
    for mode in ("native", "pure"):
        role = string_keyed_mapping(row.get(mode))
        (wheel,) = [
            p
            for p in files.values()
            if p.suffix == ".whl"
            and (p.name.endswith("-none-any.whl") == (mode == "pure"))
        ]
        if not role or role.get("wheel_sha256") != file_sha256(wheel):
            raise ValueError("wheel role mismatch")
        for suffix in (
            "manifest.json",
            "verification.json",
            "build.json",
            "generic_even_h_installed.json",
            "linux_native_inventory.json",
        ):
            if wheel.parent / suffix not in files.values():
                raise ValueError("missing installed qualification")
    if file_sha256(receipt) != digest:
        raise ValueError("review changed")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    for key in ("digest", "base", "commit"):
        parser.add_argument("--" + key, required=True)
    args = parser.parse_args()
    verify(Path.cwd(), args.receipt, args.digest, args.base, args.commit)
    print(
        json.dumps(
            dict(
                tier="integration_scoped",
                release_certified=False,
                reviewed_commit=args.commit,
                review_sha256=args.digest,
            )
        )
    )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
