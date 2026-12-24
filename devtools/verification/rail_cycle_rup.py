"""RUP-check the final relation produced by a bounded coupled rail traversal.

The producer checks each chronological step using shared executable owners.
The RUP formula checks the compact entry/return inclusions and prefix equality;
it does not encode the traversal, prove Python source refinement, or establish
an unconditional physical period.
"""

from __future__ import annotations

import argparse
import json
from hashlib import sha256
from pathlib import Path

from devtools.runs import run_reported
from devtools.verification.rail_joint_invariant import FIXTURES, scan_fixture
from devtools.verification.rail_overlap import (
    RailCoverReturn,
    compose_rail_cover_return,
)
from devtools.verification.rail_rup_builder import RailFormula
from devtools.verification.rup_lrat import verify


def build_return_rup(
    result: RailCoverReturn, output: Path, tag: str
) -> dict[str, object]:
    """Check a compositional boundary relation without unrolling time in CNF."""
    if not result.entry or not result.prefix_start or result.period <= 0:
        raise ValueError("missing source or cover")
    if len(result.entry) != len(result.anchor) or len(result.image) != len(
        result.anchor
    ):
        raise ValueError("cover geometry differs across the return")
    if result.prefix_start != result.prefix_end:
        raise ValueError("source prefix does not return")
    relations: list[tuple[tuple[bytes, ...], frozenset[bytes]]] = []
    for source in (result.entry, result.image):
        for actual, target in zip(source, result.anchor, strict=True):
            if not actual or not actual <= target:
                raise ValueError("cover return escapes its anchor")
            relations.append((tuple(sorted(actual)), target))
    relations.append(((result.prefix_end,), frozenset((result.prefix_start,))))
    formula = RailFormula()
    bad, bad_domain = formula.domain(len(relations))
    domains: list[int] = []
    forbid: list[tuple[int, ...]] = []
    for index, (words, target) in enumerate(relations):
        selection, at_least = formula.domain(len(words))
        domains.append(at_least)
        forbid.append(
            tuple(
                formula.clause(-bad[index], -selected)
                for selected, word in zip(selection, words, strict=True)
                if word in target
            )
        )
    blockers = [
        formula.add((-bad[index],), (*rules, domain))
        for index, (rules, domain) in enumerate(zip(forbid, domains, strict=True))
    ]
    formula.add((), (*blockers, bad_domain))
    cnf, proof = formula.write(output, tag)
    return {
        "guard_windows": len(result.anchor),
        "anchor_words": result.anchor_words,
        "return_words": sum(map(len, result.image)),
        "period": result.period,
        "peak_bucket": result.peak,
        "relations": len(relations),
        "cnf_sha256": sha256(cnf.read_bytes()).hexdigest(),
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "checker": verify(cnf, proof),
    }


def generate(seed: int, output: Path) -> dict[str, object]:
    if type(seed) is not int or seed not in (12, 37):
        raise ValueError("unsupported source seed")
    rail, cut = {12: ("far", 108), 37: ("near", 188)}[seed]
    fixture = next(f for f in FIXTURES if (f.seed, f.rail, f.cut) == (seed, rail, cut))
    scan = scan_fixture(fixture)
    result = compose_rail_cover_return(fixture, scan, 5)
    payload = build_return_rup(result, output, f"seed{seed}-cover-return")
    return {
        "seed": seed,
        "rail": rail,
        "cut": cut,
        "anchor_tick": fixture.tick,
        "digit_ops": scan.digit_ops,
        **payload,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=(12, 37))
    args = parser.parse_args()
    from devtools.paths import report_directory

    print(
        json.dumps(
            generate(
                args.seed, report_directory("devtools.verification.rail_cycle_rup")
            ),
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
