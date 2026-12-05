"""Independent ordered-carry controls for octal spatial actions."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from tests.sequences.xor_rev8.literal import xor_oct_step


def _pairs(value: int) -> tuple[int, ...]:
    digits = tuple(map(int, format(value, "o")[::-1]))
    return tuple(8 * x + y for x, y in zip(digits, reversed(digits), strict=True))


def _value(digits: tuple[int, ...], carry: tuple[int, ...]) -> int:
    result = sum(digit << (3 * position) for position, digit in enumerate(digits))
    high = carry[0] if len(carry) == 1 else carry[0] ^ carry[1]
    return result ^ (high << (3 * len(digits)))


@pytest.mark.parametrize("mode", (2, 3, 93))
@pytest.mark.parametrize("gap", (0, 1, 2, 4, 8, 32))
def test_two_actual_actions_and_both_split_carries(mode: int, gap: int) -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-test", "octal_test")
    action = OctalSpatialAction(arena, mode)
    inlet = (0, 0) if mode == 93 else (0,)
    try:
        for phase in range(8):
            staircase = ("01234567" * 2)[phase : phase + 8]
            value = int((staircase + "0" * gap + "52521725" + "7")[::-1], 8)
            for _ in range(2):
                pairs = _pairs(value)
                split = len(pairs) // 2
                root = arena.word(pairs)
                full = action.apply(root, inlet)
                lower = action.apply(arena.word(pairs[:split]), inlet)
                upper = action.apply(arena.word(pairs[split:]), lower.carry)
                digits = arena.materialize(full.root)
                assert (
                    arena.materialize(lower.root) + arena.materialize(upper.root)
                    == digits
                )
                assert full.carry == upper.carry
                assert full.extent == max(
                    (i + 1 for i, digit in enumerate(digits) if digit), default=0
                )
                expected = xor_oct_step(value, mode)
                assert _value(digits, full.carry) == expected
                value = expected
    finally:
        action.dispose()
        arena.dispose()


def test_bad_ordered_carry_changes_a_real_seam() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-test", "octal_test")
    action = OctalSpatialAction(arena, 93)
    try:
        root = arena.word(_pairs(int("1" + "52521725" + "01234567" + "1", 8)))
        a = action.apply(root, (0, 0))
        b = action.apply(root, (1, 0))
        c = action.apply(root, (0, 1))
        assert arena.materialize(a.root) != arena.materialize(b.root)
        assert arena.materialize(a.root) != arena.materialize(c.root)
    finally:
        action.dispose()
        arena.dispose()


@pytest.mark.parametrize(("mode", "actual", "separated"), ((3, 3, 1), (93, 2, 6)))
def test_fixed_width_collision_depends_on_both_packets(
    mode: int, actual: int, separated: int
) -> None:
    words = (
        "101234567525217257",
        "101234567000000007",
        "100000000525217257",
        "100000000000000007",
    )
    combined, *isolated = (int(word[::-1], 8) for word in words)
    assert all(value.bit_length() == combined.bit_length() for value in isolated)
    prediction = 0
    for source in isolated:
        prediction ^= xor_oct_step(source, mode)
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-join-test", "octal_test")
    action = OctalSpatialAction(arena, mode)
    try:
        root = arena.word(_pairs(combined))
        result = action.apply(root, (0, 0) if mode == 93 else (0,))
        assert symbol_at(arena, result.root, 9) == actual
        assert prediction >> 27 & 7 == separated
    finally:
        action.dispose()
        arena.dispose()


def _manual_block(
    symbols: tuple[int, ...], mode: int, inlet: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    output: list[int] = []
    carry = list(inlet)
    for symbol in symbols:
        x, y = divmod(symbol, 8)
        if mode == 93:
            carry9, digit9 = divmod(9 * y + carry[0], 8)
            carry3, digit3 = divmod(3 * y + carry[1], 8)
            output.append(digit9 ^ digit3)
            carry = [carry9, carry3]
        else:
            next_carry, digit = divmod(mode * y + carry[0], 8)
            output.append(x ^ digit)
            carry = [next_carry]
    return tuple(output), tuple(carry)


def _repeat_carry(
    symbols: tuple[int, ...], mode: int, inlet: tuple[int, ...], count: int
) -> tuple[int, ...]:
    seen: dict[tuple[int, ...], int] = {}
    i = 0
    while i < count:
        if inlet in seen:
            period = i - seen[inlet]
            skip = (count - i) // period
            if skip:
                i += skip * period
                continue
        seen[inlet] = i
        _, inlet = _manual_block(symbols, mode, inlet)
        i += 1
    return inlet


@pytest.mark.parametrize("mode", (2, 3, 93))
def test_huge_compressed_source_keeps_boundary_carries(mode: int) -> None:
    prefix, motif, suffix = "701234567", "76525243", "525217257"

    def pairs(a: str, b: str) -> tuple[int, ...]:
        return tuple(8 * int(x) + int(y) for x, y in zip(a, b, strict=True))

    low = pairs(prefix, suffix[::-1])
    middle = pairs(motif, motif[::-1])
    high = pairs(suffix, prefix[::-1])
    repeats = 2**128
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-huge-test", "octal_test")
    action = OctalSpatialAction(arena, mode)
    try:
        root = arena.concat_many(
            (
                arena.word(low),
                arena.repeat(arena.word(middle), repeats),
                arena.word(high),
            )
        )
        inlet = (0, 0) if mode == 93 else (0,)
        result = action.apply(root, inlet)
        first, carry = _manual_block(low, mode, inlet)
        carry = _repeat_carry(middle, mode, carry, repeats)
        last, final = _manual_block(high, mode, carry)
        size = len(low) + len(middle) * repeats + len(high)
        assert arena.nodes[result.root].length == size
        assert result.carry == final
        assert tuple(symbol_at(arena, result.root, i) for i in range(len(low))) == first
        assert (
            tuple(
                symbol_at(arena, result.root, size - len(high) + i)
                for i in range(len(high))
            )
            == last
        )
        assert len(arena.nodes) < 50_000
    finally:
        action.dispose()
        arena.dispose()
