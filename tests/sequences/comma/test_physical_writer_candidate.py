"""Independent literal spot checks for the untrusted physical writer."""

from typing import Literal

import pytest

from number_compiler.sequences.comma.physical_writer_candidate import (
    physical_first_stop,
)


def _children(value: int) -> list[int]:
    children = []
    for leading in range(1, 10):
        child = value + 10 * (value % 10) + leading
        if int(str(child)[0]) == leading:
            children.append(child)
    return children


def test_n2_phase_ten_first_fork() -> None:
    result = physical_first_stop("N", 2, 10)
    assert (result.source, result.duration, result.terminal) == (
        19999999999,
        143298005692,
        6999999999963,
    )
    assert (result.fork_digit, result.exponent, result.elapsed_decades) == (7, 12, 2)
    assert result.at(result.duration) == result.terminal
    assert _children(result.terminal) == [6999999999999, 7000000000000]


@pytest.mark.parametrize("kind", ["N", "Z"])
@pytest.mark.parametrize("digit", range(2, 10))
def test_bounded_literal_cuts(kind: Literal["N", "Z"], digit: int) -> None:
    result = physical_first_stop(kind, digit, 5)
    value = result.source
    for offset in range(min(60, result.duration)):
        assert result.at(offset) == value
        (value,) = _children(value)
    assert result.at(min(60, result.duration)) == value
    for fragment in result.fragments:
        for offset in {0, fragment.steps // 2, fragment.steps - 1}:
            assert _children(fragment.at(offset)) == [fragment.at(offset + 1)]
    children = _children(result.terminal)
    assert len(children) == (0 if result.fork_digit is None else 2)


def test_exponent_admission_and_cut_bounds() -> None:
    with pytest.raises(ValueError, match="at least five"):
        physical_first_stop("N", 2, 4)
    result = physical_first_stop("N", 2, 5)
    for offset in (-1, result.duration + 1):
        with pytest.raises(ValueError, match="outside"):
            result.at(offset)
