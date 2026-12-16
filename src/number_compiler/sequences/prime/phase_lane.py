"""Consecutive odd survivors and their exact trial-lane work contract."""

from collections.abc import Callable, Sequence
from math import isqrt
from typing import cast

from number_compiler.sequences.prime import balanced_count

SEGMENT_NODES = 4096  # 32 KiB including native vectors, returned events and masks.
_SEGMENT_ODDS = 512


def validate_lane(
    factors: Sequence[int], depth: int, root: int, max_stages: int
) -> None:
    if (
        type(root) is not int
        or root < 2
        or type(max_stages) is not int
        or max_stages < 1
    ):
        raise ValueError("invalid prime phase-lane horizon or stage budget")
    if not factors or depth != len(factors) or factors[0] != 2:
        raise RuntimeError("phase-lane discovery needs a certified consecutive prefix")


def scalar_survivor(
    factors: Sequence[int], root: int, charge: Callable[[int], None]
) -> tuple[int | None, int, bool]:
    previous = factors[-1]
    if previous >= root:
        return None, 0, True
    square = previous * previous
    start = 3 if previous == 2 else previous + 2
    tested = 0
    for candidate in range(start, min(root, square) + 1, 2):
        tested += 1
        charge(candidate.bit_length())
        removed = False
        for i in range(1, len(factors)):
            factor = factors[i]
            if factor * factor > candidate:
                break
            charge(candidate.bit_length() + factor.bit_length())
            if not candidate % factor:
                removed = True
                break
        if not removed:
            return candidate, tested, False
    return None, tested, root <= square


def _check_segment(start: int, end: int, bitmap: int, work: int, bits: int) -> None:
    """Check the survivor set and both aggregate costs with odd-slot masks.

    Candidate n pays for each odd prime p up to sqrt(n) until its first
    divisor. At p use just the still live positions at or above p squared.
    Weight their bit lengths by splitting at powers of two.
    """
    length = (end - start) // 2 + 1
    live = (1 << length) - 1
    boundaries = tuple(
        (1 << (((1 << i) - start + 1) // 2)) - 1
        for i in range(start.bit_length(), end.bit_length())
    )

    def bit_sum(slots: int) -> int:
        return end.bit_length() * slots.bit_count() - sum(
            (slots & edge).bit_count() for edge in boundaries
        )

    total = length
    cost = bit_sum(live)
    basis = (1 << (isqrt(end) + 1)) - 1
    for p in range(3, isqrt(end) + 1, 2):
        if not (basis >> p) & 1:
            continue
        stride = (1 << p) - 1
        basis &= ~(((1 << (p * (isqrt(end) // p + 1))) - 1) // stride << p)
        cut = max(0, (p * p - start) // 2)
        trials = live & (-1 << cut)
        total += trials.bit_count()
        cost += bit_sum(trials) + p.bit_length() * trials.bit_count()
        first = cut + ((-(start + 2 * cut) * ((p + 1) // 2)) % p)
        multiples = ((1 << (p * ((length + p - 1) // p))) - 1) // stride
        live &= ~(multiples << first)
    if (live, total, cost) != (bitmap, work, bits):
        raise ValueError("invalid prime phase segment or work receipt")


def verified_segment(
    previous: int, root: int, count: int
) -> tuple[tuple[int, ...], int, int] | None:
    """A partial segment is never published. The scalar lane owns any miss."""
    native = getattr(balanced_count.load_kernel(), "phase_lane_batch", None)
    if native is None or root > 65536 or previous >= root:
        return None
    try:
        raw: object = native(previous, root, count, _SEGMENT_ODDS)
    except NotImplementedError:
        return None
    if type(raw) is not tuple or len(cast(tuple[object, ...], raw)) != 5:
        raise ValueError("invalid prime phase receipt")
    records, tail, work_tail, bits_tail, complete = cast(
        tuple[object, object, object, object, object], raw
    )
    if type(records) is not list or type(complete) is not bool:
        raise ValueError("invalid prime phase events")
    events = cast(list[object], records)
    if len(events) < count:
        return None
    if len(events) != count or any(
        type(v) is not int or v != 0 for v in (tail, work_tail, bits_tail)
    ):
        raise ValueError("invalid prime phase tail")
    start = 3 if previous == 2 else previous + 2
    examined = work = bits = bitmap = 0
    factors: list[int] = []
    for entry in events:
        if type(entry) is not tuple or len(cast(tuple[object, ...], entry)) != 4:
            raise ValueError("invalid prime phase entry")
        row = cast(tuple[int, int, int, int], entry)
        if any(type(v) is not int or v < 1 for v in row):
            raise ValueError("invalid prime phase charge")
        prime, seen, w, b = row
        examined += seen
        if (
            examined > _SEGMENT_ODDS
            or prime != start + 2 * (examined - 1)
            or prime > min(root, previous * previous)
        ):
            raise ValueError("invalid prime phase alignment")
        bitmap |= 1 << (examined - 1)
        previous = prime
        factors.append(prime)
        work += w
        bits += b
    _check_segment(start, previous, bitmap, work, bits)
    return tuple(factors), work, bits
