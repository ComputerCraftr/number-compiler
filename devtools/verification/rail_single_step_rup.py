"""Check one source-linked window-cover step, not a periodic guard return.

The finite source replay and source-to-formula construction are executable
premises. RUP checks only the resulting finite CNF; this is not an Isabelle
refinement or an all-future closure theorem.
"""

from __future__ import annotations

import argparse
import json
from hashlib import sha256
from pathlib import Path

from devtools.runs import run_reported
from devtools.verification.rail_joint_invariant import FIXTURES as FIXTURES
from devtools.verification.rail_joint_invariant import (
    Fixture,
    advance_rail_aperture,
    rail_growth,
)
from devtools.verification.rail_joint_invariant import (
    rail_prefix_image as rail_prefix_image,
)
from devtools.verification.rail_overlap import (
    advance_rail_windows as advance_rail_windows,
)
from devtools.verification.rail_scanner import MISSING, scan_rails_window
from devtools.verification.rup_lrat import verify


def _width(seed: int, tick: int) -> int:
    offsets = {37: (0, 1, 2, 2), 12: (2, 2, 2, 3)}
    if seed not in offsets:
        raise ValueError("unsupported physical width contract")
    return 2 * (tick // 4) + offsets[seed][tick % 4]


def _scalar_row(row: bytes, right: bool, inlet: int) -> bytes:
    neighbors = row[1:] + bytes([inlet]) if right else bytes([inlet]) + row[:-1]
    return bytes(
        divmod(2 * digit + int(adjacent >= 5), 10)[1]
        for digit, adjacent in zip(row, neighbors, strict=True)
    )


def _scalar_aperture(
    f: Fixture, tick: int, edge: int, aperture: bytes, exterior: int
) -> bytes:
    right = (tick % 2 == 0) == (f.rail == "near")
    if not right:
        return _scalar_row(aperture, False, edge)
    if rail_growth(f.seed, tick):
        return (
            bytes([divmod(2 * edge + int(aperture[0] >= 5), 10)[1]])
            + _scalar_row(aperture, True, 0)[:-1]
        )
    return _scalar_row(aperture, True, exterior)


def generate(seed: int, stage: str, output: Path) -> dict[str, object]:
    if type(seed) is not int or stage not in {"anchor", "demand", "wrap"}:
        raise ValueError("unsupported seed or phase selection")
    requested = {37: ("near", 188), 12: ("far", 108)}
    if seed not in requested:
        raise ValueError("unsupported source fixture")
    rail, cut = requested[seed]
    fixture = next(f for f in FIXTURES if (f.seed, f.rail, f.cut) == (seed, rail, cut))
    phase = {"anchor": 0, "demand": 1, "wrap": fixture.period - 1}[stage]
    tick = fixture.tick + phase
    widths = (_width(seed, tick), _width(seed, tick + 1))
    cuts = tuple(
        sorted(
            set(range(1, cut + fixture.aperture_width + 1))
            | {w for width in widths for w in (width, width + 1)}
        )
    )
    scan = scan_rails_window(
        seed,
        tick,
        tick + 1,
        cuts,
        max_digit_ops=20_000_000,
        max_trace_bytes=4 * len(cuts),
    )
    rows = scan.near if rail == "near" else scan.far
    for slot, width in enumerate(widths):
        if rows[width][slot] == MISSING or rows[width + 1][slot] != MISSING:
            raise ValueError("physical source width mismatch")

    def word(start: int, stop: int, slot: int) -> bytes:
        out = bytes(rows[c][slot] for c in range(start, stop))
        if MISSING in out:
            raise ValueError("missing source digit")
        return out

    prefix = word(1, cut, 0)
    aperture = word(cut, cut + fixture.aperture_width, 0)
    next_prefix = word(1, cut, 1)
    next_aperture = word(cut, cut + fixture.aperture_width, 1)
    if stage == "anchor" and "".join(map(str, aperture)) != fixture.aperture:
        raise ValueError("literal source entry mismatch")
    right = (tick % 2 == 0) == (rail == "near")
    growth = rail_growth(seed, tick)
    feedback = 5 * int(aperture[0] >= 5)
    if rail_prefix_image(fixture, tick, prefix, feedback) != next_prefix:
        raise ValueError("literal source feedback mismatch")
    span = 5
    initial = tuple(
        frozenset((aperture[i : i + span],)) for i in range(len(aperture) - span + 1)
    )
    cover = advance_rail_windows(initial, prefix[-1], right, growth, 512)
    outputs = tuple(
        advance_rail_aperture(fixture, tick, prefix[-1], aperture, bit)
        for bit in (0, 5)
    )
    for bit, observed in zip((0, 5), outputs, strict=True):
        if observed != _scalar_aperture(fixture, tick, prefix[-1], aperture, bit):
            raise ValueError("source action differs from independent scalar rule")
        if observed[0] != next_aperture[0]:
            raise ValueError("free exterior changed cut readout")
        if any(observed[i : i + span] not in bucket for i, bucket in enumerate(cover)):
            raise ValueError("source transition escapes proposed cover")
    if stage == "demand" and outputs[0] == outputs[1]:
        raise ValueError("free-exterior control is vacuous")
    if next_aperture not in outputs:
        raise ValueError("literal physical successor is not covered")

    clauses: list[tuple[int, ...]] = []
    variables = 0

    def clause(*lits: int) -> int:
        clauses.append(lits)
        return len(clauses)

    def domain(size: int) -> tuple[tuple[int, ...], int]:
        nonlocal variables
        values = tuple(range(variables + 1, variables + size + 1))
        variables += size
        at_least = clause(*values)
        for index, left in enumerate(values):
            for right in values[index + 1 :]:
                clause(-left, -right)
        return values, at_least

    choice, choice_domain = domain(2)
    digits = [domain(10)[0] for _ in aperture]
    source_rules = [
        [clause(-choice[side], digits[i][digit]) for i, digit in enumerate(row)]
        for side, row in enumerate(outputs)
    ]
    bad, bad_domain = domain(len(cover) + 1)
    cover_rules: list[dict[bytes, int]] = []
    for i, bucket in enumerate(cover):
        cover_rules.append(
            {
                word: clause(
                    -bad[i], *(-digits[i + j][digit] for j, digit in enumerate(word))
                )
                for word in sorted(bucket)
            }
        )
    read_rule = clause(-bad[-1], -digits[0][next_aperture[0]])
    initial_count = len(clauses)
    additions: list[str] = []

    def add(lits: tuple[int, ...], hints: tuple[int, ...]) -> int:
        index = initial_count + len(additions) + 1
        additions.append(" ".join(map(str, (index, *lits, 0, *hints, 0))) + "\n")
        return index

    blockers: list[int] = []
    for side, row in enumerate(outputs):
        hints = list(source_rules[side])
        for i in range(len(cover)):
            hints.append(cover_rules[i][row[i : i + span]])
        hints.extend((read_rule, bad_domain))
        blockers.append(add((-choice[side],), tuple(hints)))
    add((), (*blockers, choice_domain))
    output.mkdir(parents=True, exist_ok=True)
    tag = f"seed{seed}-{stage}"
    cnf, proof = output / f"{tag}.cnf", output / f"{tag}.lrat"
    cnf.write_text(
        f"p cnf {variables} {initial_count}\n"
        + "".join(" ".join(map(str, (*row, 0))) + "\n" for row in clauses),
        encoding="ascii",
    )
    proof.write_text("".join(additions), encoding="ascii")
    result = verify(cnf, proof)
    return {
        "seed": seed,
        "stage": stage,
        "distinct_exterior_outputs": outputs[0] != outputs[1],
        "rail": rail,
        "cut": cut,
        "tick": tick,
        "phase": phase,
        "next_phase": (phase + 1) % fixture.period,
        "literal_widths": widths,
        "feedback": feedback,
        "readout": next_aperture[0],
        "guard_windows": len(cover),
        "source_digit_ops": scan.digit_ops,
        "cnf_sha256": sha256(cnf.read_bytes()).hexdigest(),
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "checker": result,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=(12, 37))
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--stage", choices=("anchor", "demand", "wrap"), default="anchor"
    )
    args = parser.parse_args()
    print(json.dumps(generate(args.seed, args.stage, args.output), sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
