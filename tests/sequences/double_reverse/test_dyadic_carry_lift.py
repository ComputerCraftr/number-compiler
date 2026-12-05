"""Source-anchored carry and outer-digit projection through depth 322."""

from __future__ import annotations

from collections import deque
from collections.abc import Callable

import pytest

from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from number_compiler.sequences.double_reverse import dyadic_residue
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from tests.support.private_attributes import private_test_attribute


def _load_carry_action() -> Callable[[bytes, bytes, int], object]:
    action = private_test_attribute(dyadic_residue, "_carry_digits")
    assert callable(action)
    return action


_CARRY_ACTION = _load_carry_action()


def _carry_digits(source: bytes, second: bytes, quiet: int) -> bytes:
    result: object = _CARRY_ACTION(source, second, quiet)
    assert isinstance(result, bytes)
    return result


def _literal_step(source: bytes) -> bytes:
    # Work in canonical low-to-high order. Doubling each raw digit supplies
    # its own carry-out independently of the incoming bit.
    canonical = source.lstrip(b"\0")
    reversed_source = canonical[::-1]
    even = reversed_source.translate(_DOUBLE)
    carry = reversed_source.translate(_CARRY)
    output = (int.from_bytes(even + b"\0") | int.from_bytes(b"\0" + carry)).to_bytes(
        len(even) + 1
    )
    return output.rstrip(b"\0") or b"\0"


_DOUBLE = bytes([2 * d % 10 for d in range(10)] + [0] * 246)
_CARRY = bytes([d // 5 for d in range(10)] + [0] * 246)
_DEPTH = 322
_LOWER = _DEPTH + 1
_ENTRY = 16384


def _distinction(left: bytes, right: bytes) -> int:
    return next(
        (
            d
            for d, pair in enumerate(zip(left, right, strict=True), 1)
            if pair[0] != pair[1]
        ),
        _LOWER + 1,
    )


def _carry_distinction(left: bytes, right: bytes) -> int:
    carry = 0
    for depth, (a, b) in enumerate(zip(left, right, strict=True), 1):
        carry, digit = divmod(carry + 198 * (a - b), 10)
        if digit:
            return depth
    return _LOWER + 1


def _high_after_reverse(low: bytes) -> bytes:
    carry = low[0] // 5
    high = bytes((2 * a % 10) + b // 5 for a, b in zip(low[:-1], low[1:], strict=True))
    return ((bytes([carry]) if carry else b"") + high)[:_DEPTH]


@pytest.mark.parametrize("seed", (1, 168, 196))
def test_dyadic_aperture_matches_both_physical_width_branches(seed: int) -> None:
    # The fixed prefix gives these sources room for two disjoint bands and
    # lets four successive points exercise the complete physical width clock.
    anchor = reverse_multiply_literal(seed, 32, 2)
    width = 5
    seen_shifts: set[int] = set()
    for _ in range(4):
        row = bytes(int(digit) for digit in reversed(str(anchor)))
        assert len(row) >= 2 * (width + 1)
        quiet = int(row[0] < 5)
        seen_shifts.add(quiet)
        endpoint = reverse_multiply_literal(anchor, 2, 2)
        exact = bytes(int(digit) for digit in reversed(str(endpoint)))[:width]
        assert two_tick_aperture(row[: width + 1], quiet, width) == exact
        anchor = reverse_multiply_literal(anchor, 1, 2)
    assert seen_shifts == {0, 1}


@pytest.mark.exhaustive
@pytest.mark.parametrize(
    ("seed", "periods", "collars", "counts"),
    [
        (
            1,
            ((1, 1), (2, 3), (7, 12), (18, 36), (52, 72), (80, 216), (109, 432)),
            (8, 8, 8, 8),
            (2964, 2151, 2664, 2046),
        ),
        (
            168,
            ((1, 1), (2, 3), (7, 12), (18, 36), (51, 72), (80, 216), (108, 432)),
            (8, 8, 8, 4),
            (2310, 2804, 1983, 1460),
        ),
        (
            196,
            (
                (1, 1),
                (2, 3),
                (7, 6),
                (8, 12),
                (14, 24),
                (19, 72),
                (28, 144),
                (151, 288),
                (152, 576),
            ),
            (8, 8, 8, 12),
            (2728, 3939, 2868, 2403),
        ),
    ],
)
def test_closed_joint_outer_and_carry_lift(
    seed: int,
    periods: tuple[tuple[int, int], ...],
    collars: tuple[int, int, int, int],
    counts: tuple[int, int, int, int],
) -> None:
    period = periods[-1][1]
    ticks = 4 * period
    row = bytes(int(d) for d in reversed(str(seed)))
    exact = seed
    low: list[bytes] = []
    high: list[bytes] = []
    for tick in range(_ENTRY + ticks + 4):
        if tick < 64:
            assert row == bytes(int(d) for d in reversed(str(exact)))
            exact = 2 * int(str(exact)[::-1])
        if tick >= _ENTRY:
            low.append(row[: _LOWER + max(collars) + 1])
            high.append(row[-_DEPTH:][::-1])
        row = _literal_step(row)

    assert high[ticks] == high[0]
    shifts = [int(digits[0] < 5) for digits in low]
    corrections = [
        _carry_digits(low[t][:_LOWER], low[t + 2], shifts[t + 2]) for t in range(ticks)
    ]
    for phase, (collar, count) in enumerate(zip(collars, counts, strict=True)):
        width = _LOWER + collar
        shift, second_shift = shifts[phase], shifts[phase + 2]
        assert shift + second_shift == 1
        queue = deque([(phase, low[phase][:width])])
        seen = set(queue)
        while queue:
            tick, suffix = queue.popleft()
            assert suffix[0] and (suffix[0] < 5) == shift
            assert suffix[:_LOWER] == low[tick][:_LOWER]
            assert _high_after_reverse(suffix[:_LOWER]) == high[(tick + 1) % ticks]
            for exterior in range(10):
                middle = two_tick_aperture(
                    suffix + bytes([exterior]), shift, width + second_shift
                )
                assert middle[0] and (middle[0] < 5) == second_shift
                assert (
                    _carry_digits(suffix[:_LOWER], middle, second_shift)
                    == corrections[tick]
                )
                successor = (
                    (tick + 4) % ticks,
                    two_tick_aperture(middle, second_shift, width),
                )
                if successor not in seen:
                    assert len(seen) < count
                    queue.append(successor)
                    seen.add(successor)
        assert len(seen) == count

    first_conflicts: dict[int, tuple[int, int, int]] = {}
    for divisor in range(1, period):
        if period % divisor:
            continue
        shifted = [(t + 4 * divisor) % ticks for t in range(ticks)]
        first_conflicts[divisor] = (
            min(
                _carry_distinction(corrections[t], corrections[u])
                for t, u in enumerate(shifted)
            ),
            min(
                _distinction(corrections[t], corrections[u])
                for t, u in enumerate(shifted)
            ),
            min(
                min(
                    _distinction(low[t][:_DEPTH], low[u][:_DEPTH]),
                    _distinction(high[t], high[u]),
                )
                for t, u in enumerate(shifted)
            ),
        )
    for divisor, conflicts in first_conflicts.items():
        separating_depth = next(
            depth for depth, primitive in periods if divisor % primitive
        )
        assert conflicts == (separating_depth,) * 3
    for (start, expected), (next_depth, _) in zip(
        periods, (*periods[1:], (_DEPTH + 1, 0)), strict=True
    ):
        stop = next_depth - 1
        for projection in range(3):
            assert (
                min(
                    (
                        p
                        for p, conflicts in first_conflicts.items()
                        if conflicts[projection] > stop
                    ),
                    default=period,
                )
                == expected
            )
            if start > 1:
                previous = max(p for depth, p in periods if depth < start)
                assert first_conflicts[previous][projection] == start
