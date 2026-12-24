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
from devtools.verification.rail_joint_invariant import (
    FIXTURES,
    NEW_FIXTURES,
    PHYSICAL_FIXTURES,
    Fixture,
    scan_fixture,
)
from devtools.verification.rail_overlap import (
    RailCoverReturn,
    compose_rail_cover_return,
)
from devtools.verification.rail_rup_builder import RailFormula
from devtools.verification.rup_lrat import verify


def _boundary_digest(result: RailCoverReturn) -> bytes:
    """Bind all represented words and both driver endpoints, not just counts."""
    digest = sha256(b"rail-cover-boundary-v1\0")

    def add(value: bytes) -> None:
        digest.update(len(value).to_bytes(4, "big"))
        digest.update(value)

    digest.update(result.period.to_bytes(8, "big"))
    add(result.prefix_start)
    add(result.prefix_end)
    for cover in (result.entry, result.anchor, result.image):
        digest.update(len(cover).to_bytes(4, "big"))
        for bucket in cover:
            digest.update(len(bucket).to_bytes(4, "big"))
            for word in sorted(bucket):
                add(word)
    return digest.digest()


def _commit_boundary(formula: RailFormula, digest: bytes) -> None:
    """Give each commitment bit a fixed DIMACS variable and unit clause."""
    for byte in digest:
        for shift in range(7, -1, -1):
            formula.variables += 1
            literal = formula.variables
            formula.clause(literal if byte & (1 << shift) else -literal)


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
    commitment = _boundary_digest(result)
    _commit_boundary(formula, commitment)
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
        "boundary_sha256": commitment.hex(),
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


_SUPPORTED = {
    (12, 108): "far",
    (37, 188): "near",
    (97, 157): "far",
    (97, 158): "far",
    (196, 151): "far",
    (196, 152): "far",
}
_DEFAULT_CUT = {12: 108, 37: 188, 97: 157, 196: 151}


def source_fixture(seed: int, cut: int | None = None) -> Fixture:
    if type(seed) is not int or seed not in _DEFAULT_CUT:
        raise ValueError("unsupported source seed")
    if cut is None:
        cut = _DEFAULT_CUT[seed]
    if type(cut) is not int or (seed, cut) not in _SUPPORTED:
        raise ValueError("unsupported source cut")
    rail = _SUPPORTED[seed, cut]
    return next(
        f
        for f in (*FIXTURES, *NEW_FIXTURES, *PHYSICAL_FIXTURES)
        if (f.seed, f.rail, f.cut) == (seed, rail, cut)
    )


def generate(seed: int, output: Path, *, cut: int | None = None) -> dict[str, object]:
    fixture = source_fixture(seed, cut)
    scan = scan_fixture(fixture)
    result = compose_rail_cover_return(fixture, scan, 5)
    # Retain the original names for the already published source cases.
    tag = (
        f"seed{seed}-cover-return"
        if seed in (12, 37)
        else f"seed{seed}-cut{fixture.cut}-cover-return"
    )
    payload = build_return_rup(result, output, tag)
    return {
        "seed": seed,
        "rail": fixture.rail,
        "cut": fixture.cut,
        "anchor_tick": fixture.tick,
        "digit_ops": scan.digit_ops,
        **payload,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=(12, 37, 97, 196))
    parser.add_argument("--cut", type=int)
    args = parser.parse_args()
    from devtools.paths import report_directory

    print(
        json.dumps(
            generate(
                args.seed,
                report_directory("devtools.verification.rail_cycle_rup"),
                cut=args.cut,
            ),
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
