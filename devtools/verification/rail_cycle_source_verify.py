"""Independently bind a compact RUP boundary miter to literal source evolution.

The verifier does not accept a producer's RailCoverReturn. It replays the seed
using integer reversal, reconstructs each source prefix and aperture, checks
feedback and both free-exterior window joins using a separate scalar rule, and
rebuilds the exact boundary CNF before checking the supplied RUP proof. This is
bounded executable evidence, not Isabelle or a source-refinement theorem.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from devtools.runs import run_reported
from devtools.verification.rail_cycle_rup import source_fixture
from devtools.verification.rail_joint_invariant import Fixture
from devtools.verification.rail_rup_builder import RailFormula
from devtools.verification.rup_lrat import verify

_Windows = tuple[frozenset[bytes], ...]
_MAX_FILE_BYTES = 16_000_000
_MAX_SOURCE_DIGITS = 3_000
_MAX_BUCKET = 512


@dataclass(frozen=True, slots=True)
class SourceBoundary:
    """Independently reconstructed finite source boundary; not an issuer."""

    entry: _Windows
    anchor: _Windows
    image: _Windows
    prefix_start: bytes
    prefix_end: bytes
    period: int
    peak: int
    checked_phases: int


def _row(digits: bytes, right: bool, inlet: int) -> bytes:
    neighbors = digits[1:] + bytes((inlet,)) if right else bytes((inlet,)) + digits[:-1]
    return bytes(
        divmod(2 * digit + int(neighbor >= 5), 10)[1]
        for digit, neighbor in zip(digits, neighbors, strict=True)
    )


def _windows(windows: _Windows, edge: int, right: bool, growth: bool) -> _Windows:
    """Build all compatible local joins without using the producer's action."""
    result: list[frozenset[bytes]] = []
    if not right:
        result.append(frozenset(_row(word, False, edge) for word in windows[0]))
    elif growth:
        result.append(
            frozenset(
                _row(bytes((edge,)) + word[:-1], True, word[-1]) for word in windows[0]
            )
        )
    for left, right_bucket in zip(windows, windows[1:], strict=False):
        joined = set()
        for previous in left:
            for following in right_bucket:
                if previous[1:] != following[:-1]:
                    continue
                if right:
                    joined.add(_row(previous, True, following[-1]))
                else:
                    joined.add(_row(following, False, previous[0]))
                if len(joined) > _MAX_BUCKET:
                    raise ValueError("independent overlap bucket budget exceeded")
        result.append(frozenset(joined))
    if right and not growth:
        result.append(
            frozenset(
                _row(word, True, inlet) for word in windows[-1] for inlet in (0, 5)
            )
        )
    if len(result) != len(windows) or any(
        not bucket or len(bucket) > _MAX_BUCKET for bucket in result
    ):
        raise ValueError("independent overlap image is empty or oversized")
    return tuple(result)


def _right(fixture: Fixture, tick: int) -> bool:
    return (tick % 2 == 0) == (fixture.rail == "near")


def _growth(seed: int, tick: int) -> bool:
    return tick % 4 in ((0, 1) if seed in (37, 97) else (2, 3))


def _prefix(fixture: Fixture, tick: int, prefix: bytes, feedback: int) -> bytes:
    right = _right(fixture, tick)
    if not right:
        return _row(prefix, False, 0)
    if _growth(fixture.seed, tick):
        return bytes((1,)) + _row(prefix, True, 0)[:-1]
    return _row(prefix, True, feedback)


def _source_trace(fixture: Fixture) -> tuple[list[bytes], bytes, bytes]:
    """Replay the literal integer; retain one bounded driver/output period."""
    start, period, cut = fixture.tick, fixture.period, fixture.cut
    stop = start + period
    if stop > 5_000 or cut + fixture.aperture_width > 256:
        raise ValueError("independent source replay bound exceeded")
    if fixture.sheets not in (2, 3) or period % fixture.sheets:
        raise ValueError("invalid driver sheet count")
    base, offsets = {
        12: (1, (2, 2, 2, 3)),
        37: (7, (0, 1, 2, 2)),
        97: (3, (2, 3, 4, 4)),
        196: (10, (-2, -1, -1, -1)),
    }[fixture.seed]
    witness_ticks = set((*fixture.sharp, *fixture.split_half, *fixture.split_third))
    witnesses: dict[int, int] = {}
    prefixes: list[bytes] = []
    output = bytearray()
    aperture = b""
    value = fixture.seed
    for tick in range(stop + 1):
        text = str(value)
        if len(text) > _MAX_SOURCE_DIGITS:
            raise ValueError("independent source width budget exceeded")
        if tick >= base and len(text) != 2 * (tick // 4) + offsets[tick % 4]:
            raise ValueError("independent physical width mismatch")
        if tick == start and len(text) != fixture.physical_width:
            raise ValueError("independent source entry width mismatch")
        leading = (tick % 2 == 1) == (fixture.rail == "near")
        digits = text if leading else text[::-1]
        if tick in witness_ticks:
            if len(digits) < cut:
                raise ValueError("independent witness cut is unavailable")
            witnesses[tick] = ord(digits[cut - 1]) - 48
        if tick >= start:
            if len(digits) < cut + fixture.aperture_width - 1:
                raise ValueError("independent source aperture is unavailable")
            prefixes.append(bytes(ord(digit) - 48 for digit in digits[: cut - 1]))
            if tick < stop:
                output.append(ord(digits[cut - 1]) - 48)
            if tick == start:
                aperture = bytes(
                    ord(digit) - 48
                    for digit in digits[cut - 1 : cut - 1 + fixture.aperture_width]
                )
        if tick != stop:
            value = 2 * int(text[::-1])
    if "".join(map(str, aperture)) != fixture.aperture:
        raise ValueError("independent source entry mismatch")
    for index, (left, right) in enumerate(
        (fixture.sharp, fixture.split_half, fixture.split_third)
    ):
        observed = (witnesses[left], witnesses[right])
        if observed[0] == observed[1] or (
            fixture.witness_digits is not None
            and observed != fixture.witness_digits[index]
        ):
            raise ValueError("independent period witness mismatch")
    pitch = period // fixture.sheets
    if (
        pitch % 4
        or prefixes[pitch:period] != prefixes[: period - pitch]
        or prefixes[-1] != prefixes[0]
    ):
        raise ValueError("independent prefix driver does not return")
    for phase in range(pitch):
        tick = start + phase
        low = _prefix(fixture, tick, prefixes[phase], 0)
        high = _prefix(fixture, tick, prefixes[phase], 5)
        if (low != high) != (tick % 4 == fixture.demand):
            raise ValueError("independent feedback demand mismatch")
    return prefixes[:pitch], bytes(output), aperture


def reconstruct(seed: int, *, cut: int | None = None) -> SourceBoundary:
    """Recompute the coupled relation from the literal physical seed."""
    fixture = source_fixture(seed, cut)
    table, outputs, aperture = _source_trace(fixture)
    span = 5
    entry = tuple(
        frozenset((aperture[i : i + span],)) for i in range(len(aperture) - span + 1)
    )
    anchor = entry
    windows = entry
    peak = 1
    prefix = table[0]
    for lap in range(2):
        for phase, expected in enumerate(outputs):
            tick = fixture.tick + phase
            slot = phase % len(table)
            heads = {word[0] for word in windows[0]}
            if heads != {expected} or prefix != table[slot]:
                raise ValueError("independent source readout or prefix mismatch")
            feedback = 5 * int(expected >= 5)
            next_prefix = _prefix(fixture, tick, prefix, feedback)
            if next_prefix != table[(slot + 1) % len(table)]:
                raise ValueError("independent source feedback mismatch")
            windows = _windows(
                windows, prefix[-1], _right(fixture, tick), _growth(seed, tick)
            )
            prefix = next_prefix
            peak = max(peak, max(map(len, windows)))
        if prefix != table[0]:
            raise ValueError("independent prefix does not wrap")
        if lap == 0:
            anchor = tuple(a | b for a, b in zip(entry, windows, strict=True))
            if any(len(bucket) > _MAX_BUCKET for bucket in anchor):
                raise ValueError("independent anchor bucket budget exceeded")
            windows = anchor
    if any(
        not actual <= target for actual, target in zip(windows, anchor, strict=True)
    ):
        raise ValueError("independent image escapes anchor")
    return SourceBoundary(
        entry,
        anchor,
        windows,
        table[0],
        prefix,
        fixture.period,
        peak,
        2 * fixture.period,
    )


def _boundary_cnf(source: SourceBoundary) -> bytes:
    relations: list[tuple[tuple[bytes, ...], frozenset[bytes]]] = []
    for side in (source.entry, source.image):
        for actual, target in zip(side, source.anchor, strict=True):
            if not actual or not actual <= target:
                raise ValueError("independent boundary relation invalid")
            relations.append((tuple(sorted(actual)), target))
    if source.prefix_start != source.prefix_end:
        raise ValueError("independent prefix relation invalid")
    relations.append(((source.prefix_end,), frozenset((source.prefix_start,))))
    # Reconstruct the commitment independently: equal bucket sizes alone do
    # not bind a RUP miter to the words produced by the physical source.
    digest = sha256()
    digest.update(b"rail-cover-boundary-v1\0")
    digest.update(source.period.to_bytes(8, "big"))
    for value in (source.prefix_start, source.prefix_end):
        digest.update(len(value).to_bytes(4, "big"))
        digest.update(value)
    for cover in (source.entry, source.anchor, source.image):
        digest.update(len(cover).to_bytes(4, "big"))
        for bucket in cover:
            digest.update(len(bucket).to_bytes(4, "big"))
            for word in sorted(bucket):
                digest.update(len(word).to_bytes(4, "big"))
                digest.update(word)
    formula = RailFormula()
    for byte in digest.digest():
        for shift in range(7, -1, -1):
            formula.variables += 1
            literal = formula.variables
            formula.clause(literal if byte & (1 << shift) else -literal)
    bad, _ = formula.domain(len(relations))
    for index, (words, target) in enumerate(relations):
        choice, _ = formula.domain(len(words))
        for selected, word in zip(choice, words, strict=True):
            if word in target:
                formula.clause(-bad[index], -selected)
    text = f"p cnf {formula.variables} {len(formula.clauses)}\n"
    text += "".join(" ".join(map(str, (*row, 0))) + "\n" for row in formula.clauses)
    return text.encode("ascii")


def verify_source_return(
    seed: int, cnf: Path, proof: Path, *, cut: int | None = None
) -> dict[str, object]:
    """Bind actual source to the exact compact CNF before checking its RUP proof."""
    if not cnf.is_file() or cnf.stat().st_size > _MAX_FILE_BYTES:
        raise ValueError("missing or oversized boundary CNF")
    source = reconstruct(seed, cut=cut)
    expected = _boundary_cnf(source)
    if cnf.read_bytes() != expected:
        raise ValueError(
            "boundary CNF does not match independently reconstructed source"
        )
    checked = verify(cnf, proof)
    return {
        "seed": seed,
        "cut": source_fixture(seed, cut).cut,
        "period": source.period,
        "checked_phases": source.checked_phases,
        "guard_windows": len(source.anchor),
        "anchor_words": sum(map(len, source.anchor)),
        "peak_bucket": source.peak,
        "cnf_sha256": sha256(expected).hexdigest(),
        "checker": checked,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=(12, 37, 97, 196))
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--cut", type=int)
    args = parser.parse_args()
    print(
        json.dumps(
            verify_source_return(args.seed, args.cnf, args.proof, cut=args.cut),
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
