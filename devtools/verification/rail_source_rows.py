"""Extract deterministic source words for a pinned rail boundary miter.

This development witness reconstructs the finite source independently and
requires byte-exact agreement with the supplied CNF. It does not issue a HOL
proof, validate SHA semantics in HOL, or prove an all-future physical orbit.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import TypedDict

from devtools.runs import run_reported
from devtools.verification.rail_cycle_source_verify import (
    _boundary_cnf,  # pyright: ignore[reportPrivateUsage]
    reconstruct,
)
from devtools.verification.rail_rup_import import supported_fixture


class SourceRows(TypedDict):
    """Untrusted development witness in deterministic table order."""

    seed: int
    cut: int
    cnf_sha256: str
    words: list[list[int]]
    rows: list[list[list[int]]]


def source_rows(seed: int, cut: int, cnf: bytes) -> SourceRows:
    """Return ordered rows in an injective sorted table, after exact CNF comparison."""
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported seed/cut")
    if not cnf or len(cnf) > 16_000_000:
        raise ValueError("invalid CNF byte count")
    source = reconstruct(seed, cut=cut)
    if _boundary_cnf(source) != cnf:
        raise ValueError("source CNF mismatch")
    rows = [
        (sorted(actual), sorted(target))
        for side in (source.entry, source.image)
        for actual, target in zip(side, source.anchor, strict=True)
    ]
    rows.append(([source.prefix_end], [source.prefix_start]))
    words = sorted({word for actual, target in rows for word in (*actual, *target)})
    identifiers = {word: i for i, word in enumerate(words)}
    return {
        "seed": seed,
        "cut": cut,
        "cnf_sha256": hashlib.sha256(cnf).hexdigest(),
        "words": [list(word) for word in words],
        "rows": [
            [
                [identifiers[word] for word in actual],
                [identifiers[word] for word in target],
            ]
            for actual, target in rows
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--cut", type=int, required=True)
    parser.add_argument("--cnf", type=Path, required=True)
    args = parser.parse_args()
    with args.cnf.open("rb") as stream:
        cnf = stream.read(16_000_001)
    print(json.dumps(source_rows(args.seed, args.cut, cnf), separators=(",", ":")))


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
