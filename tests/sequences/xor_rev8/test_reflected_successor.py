"""Dense octal controls where a reflected return fails at the next seam."""

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from tests.sequences.xor_rev8.literal import xor_oct_step


def test_closed_rotors_in_the_periodic_reflected_chart() -> None:
    arena = LedgerSLPArena(ResourceLedger(), "rotor", "rotor")
    action = OctalSpatialAction(arena, 3)

    def tick(
        pairs: tuple[tuple[int, int], ...], grow: bool
    ) -> tuple[tuple[int, int], ...]:
        root = arena.word([8 * low + high for low, high in pairs])
        outputs: set[tuple[tuple[int, int], ...]] = set()
        for low_inlet in range(3):
            for high_inlet in range(3):
                rows = action.apply_reflected(root, (low_inlet,), (high_inlet,))
                if rows.forward.carry != (low_inlet,) or rows.reflected.carry != (
                    high_inlet,
                ):
                    continue
                low = tuple(arena.materialize(rows.forward.root))
                high = tuple(arena.materialize(rows.reflected.root))
                if grow:
                    high = high[1:] + high[:1]
                outputs.add(tuple(zip(low, reversed(high), strict=True)))
        assert len(outputs) == 1
        return outputs.pop()

    try:
        for grow in (False, True):
            assert tick(((1, 1),), grow) == ((2, 2),)
            assert tick(((2, 2),), grow) == ((4, 4),)
            assert tick(((4, 4),), grow) == ((1, 1),)
        for initial, shift in ((((5, 5), (0, 0)), 4), (((0, 1), (0, 3), (0, 2)), 10)):
            word: tuple[tuple[int, int], ...] = initial
            for index in range(shift * len(initial)):
                word = tick(word, bool(index % 2))
                if index == shift - 1:
                    assert word == initial[-1:] + initial[:-1]
            assert word == initial
    finally:
        action.dispose()
        arena.dispose()


def test_dense_returns_need_the_next_carry_and_width() -> None:
    value = 3
    chart: dict[int, str] = {}
    for tick in range(2215):
        if 902 <= tick <= 907 or 2210 <= tick <= 2214:
            chart[tick] = format(value, "o")[::-1]
        value = xor_oct_step(value, 3)

    def pair(tick: int, site: int) -> tuple[int, int]:
        word = chart[tick]
        return int(word[site]), int(word[-1 - site])

    def low_inlet(tick: int, site: int) -> int:
        carry = 0
        for digit in reversed(chart[tick][-site:]):
            carry = (3 * int(digit) + carry) // 8
        return carry

    assert [pair(tick, 156) for tick in range(902, 908)] == [
        (2, 2),
        (4, 4),
        (1, 1),
        (2, 2),
        (4, 4),
        (2, 2),
    ]
    assert (low_inlet(903, 156), low_inlet(906, 156)) == (1, 2)

    widths = [len(chart[tick]) for tick in range(2210, 2215)]
    assert [right - left for left, right in zip(widths, widths[1:], strict=False)] == [
        1,
        0,
        1,
        1,
    ]
    assert [pair(2210, site) for site in (617, 618)] == [(6, 0), (0, 0)]
    assert [pair(2212, site) for site in (618, 619)] == [(6, 0), (0, 0)]
    assert [pair(2214, site) for site in (619, 620)] == [(6, 0), (0, 3)]


def test_equal_observed_digit_does_not_identify_the_physical_successor() -> None:
    """One equal output digit does not bind the next width or carry chart."""
    from number_compiler.sequences.xor_rev8.spatial_rows import advance_spatial_word

    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "successor-separation", "xor_rev8")
    action = OctalSpatialAction(arena, 3)
    scratch = ledger.register("successor-separation-work", "temporary_work")
    try:
        observed: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        seam_carries: list[tuple[int, ...]] = []
        for source in (0o162, 0o112):
            digits = tuple(map(int, format(source, "o")[::-1]))
            root = arena.word(digits)
            pairs = tuple(
                8 * digit + reflected
                for digit, reflected in zip(digits, reversed(digits), strict=True)
            )
            seam_carries.append(action.apply(arena.word(pairs[:2]), (0,)).carry)
            first = advance_spatial_word(arena, action, root, scratch)
            second = advance_spatial_word(arena, action, first, scratch)
            observed.append(
                (tuple(arena.materialize(first)), tuple(arena.materialize(second)))
            )
        assert observed == [((1, 4, 1, 1), (2, 7, 5, 5)), ((1, 2, 7), (4, 2, 3))]
        assert seam_carries == [(2,), (0,)]
        assert observed[0][0][0] == observed[1][0][0]
        assert len(observed[0][0]) != len(observed[1][0])
        assert observed[0][1][0] != observed[1][1][0]
    finally:
        action.dispose()
        arena.dispose()
