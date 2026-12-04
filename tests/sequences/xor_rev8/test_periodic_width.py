"""Physical two-cycle controls derived from independent octal arithmetic."""

from __future__ import annotations

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.periodic_width import issue_periodic_width


def literal_next(value: int) -> int:
    return value ^ (3 * int(format(value, "o")[::-1], 8))


def digits(value: int, start: int, count: int) -> tuple[int, ...]:
    return tuple(
        (value >> (3 * position)) & 7 for position in range(start, start + count)
    )


@pytest.mark.parametrize("copies", (1, 2, 3, 12))
@pytest.mark.parametrize("extended", (False, True))
def test_source_two_cycle_and_arbitrary_index(copies: int, extended: bool) -> None:
    word = "1220" + "25" * copies + "3353"
    small = int(word, 8)
    seed = small << (3 * extended)
    ledger = ResourceLedger()
    source = issue_periodic_width(seed, ledger)
    assert source is not None
    value = seed
    for index in range(20):
        assert source.bit_length(index) == value.bit_length()
        for start, count in ((0, 1), (0, 10), (3, 5), (len(word) - 2, 6)):
            assert source.band(index, start, count, ledger) == digits(
                value, start, count
            )
        assert source.value(index, ledger) == value
        value = literal_next(value)
    for index in (10**100, 10**100 + 1, 2**4096 + 17):
        expected = seed if index % 2 == 0 else literal_next(seed)
        assert source.bit_length(index) == expected.bit_length()
        assert source.band(index, 0, len(word) + 3, ledger) == digits(
            expected, 0, len(word) + 3
        )
    assert source.band(2**4096, 2**4096, 5, ledger) == (0,) * 5
    assert ledger.counters["xor_rev8_periodic_admissions"] == 1


def test_known_pair_and_nonadmission_controls() -> None:
    for word in ("122353", "1223530"):
        source = issue_periodic_width(int(word, 8), ResourceLedger())
        assert source is not None
    for word in ("0", "12235300", "122352", "122354", "3", "6512"):
        assert issue_periodic_width(int(word, 8), ResourceLedger()) is None


def test_bad_indices_and_ledgers_are_rejected() -> None:
    source = issue_periodic_width(int("122353", 8), ResourceLedger())
    assert source is not None
    for args in ((-1, 0, 1), (0, -1, 1), (0, 0, 0)):
        with pytest.raises(ValueError):
            source.band(*args, ResourceLedger())
    with pytest.raises(TypeError):
        source.band(0, 0, 1, None)  # type: ignore[arg-type]
