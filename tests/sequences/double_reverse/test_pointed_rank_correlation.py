"""A shared first rank does not identify the next pointed source action."""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def _source(word: str) -> int:
    digits = ["0"] * 440
    digits[:2] = ["8", "8"]
    digits[-2:] = ["7", "1"]
    digits[408:419] = word
    return int("".join(reversed(digits)))


def _rank(left: int, digit: int) -> int:
    value = (2 * (digit % 5) + left // 5) % 5
    return 0 if value < 2 else 3 if value > 2 else 1 + digit // 5


@pytest.mark.parametrize(
    ("word", "expected"), (("13800960922", (0, 0)), ("13810960922", (0, 3)))
)
def test_correlated_pointed_source_keeps_second_block_distinct(
    word: str, expected: tuple[int, int]
) -> None:
    source = _source(word)
    value = source
    observed: list[int] = []
    for tick in range(1, 9):
        value = 2 * int(str(value)[::-1])
        if tick not in (4, 8):
            continue
        with DoubleReverseTerm(source, tick) as term:
            digit = term.pointed_stencil(414)
            left = term.pointed_stencil(415)
            assert (digit.digit, left.digit) == (
                value // 10**414 % 10,
                value // 10**415 % 10,
            )
            assert term.published_image is None
            observed.append(_rank(left.digit, digit.digit))
    assert tuple(observed) == expected
