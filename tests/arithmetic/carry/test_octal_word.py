"""Selected inlet decoding retains the shared all-inlet response contract."""

import pytest

from number_compiler.arithmetic.carry.octal_word import (
    octal_period_fixed_carries,
    octal_word_response,
    octal_word_selected_response,
    octal_word_single_native_response,
)
from tests.support.octal_word_fixture import octal_word_oracle


@pytest.mark.parametrize("mode", (2, 3))
@pytest.mark.parametrize("width", (1, 8, 20))
def test_selected_response_matches_every_full_row(mode: int, width: int) -> None:
    source = tuple((3 * index + 1) % 8 for index in range(width))
    reflected = tuple((5 * index + 2) % 8 for index in range(width))
    all_rows = octal_word_response(octal_word_oracle, source, reflected, mode)
    for inlet, expected in enumerate(all_rows):
        assert (
            octal_word_selected_response(
                octal_word_oracle, source, reflected, mode, inlet
            )
            == expected
        )


def test_invalid_selected_inlet_refuses_before_native_call() -> None:
    calls: list[int] = []

    def forbidden(*_args: int) -> tuple[tuple[int, int, int], ...]:
        calls.append(1)
        return ()

    for inlet in (-1, 2, True):
        with pytest.raises(ValueError, match="inlet"):
            octal_word_selected_response(forbidden, (1,) * 8, (2,) * 8, 2, inlet)
    assert calls == []


def test_paired_mode_retains_all_twenty_seven_inlets() -> None:
    def rows(
        _x: int, _y: int, _width: int, mode: int
    ) -> tuple[tuple[int, int, int], ...]:
        assert mode == 93
        return tuple(
            (inlet, inlet, (inlet.bit_length() + 2) // 3) for inlet in range(27)
        )

    source, reflected = (1, 2), (3, 4)
    complete = octal_word_response(rows, source, reflected, 93)
    assert len(complete) == 27
    for inlet, expected in enumerate(complete):
        assert (
            octal_word_selected_response(rows, source, reflected, 93, inlet) == expected
        )


def test_single_native_row_rejects_bad_metadata_and_inlet_before_call() -> None:
    calls: list[tuple[int, ...]] = []

    def malformed(*args: int) -> tuple[int, int, int]:
        calls.append(args)
        return 1, 0, 0

    with pytest.raises(RuntimeError, match="invalid native octal action row"):
        octal_word_single_native_response(malformed, (1,) * 8, (2,) * 8, 2, 1)
    assert len(calls) == 1
    calls.clear()
    for mode, inlet in ((2, -1), (2, 2), (3, True), (93, 0)):
        with pytest.raises(ValueError, match="inlet"):
            octal_word_single_native_response(
                malformed, (1,) * 8, (2,) * 8, mode, inlet
            )
    assert calls == []


def test_period_fixed_carries_match_every_small_literal_word() -> None:
    from itertools import product

    for width in range(1, 5):
        for word in product(range(8), repeat=width):
            for multiplier in (2, 3):
                expected: list[int] = []
                for inlet in range(multiplier):
                    state = inlet
                    for digit in reversed(word):
                        state = (multiplier * digit + state) // 8
                    if state == inlet:
                        expected.append(inlet)
                assert octal_period_fixed_carries(
                    list(word), 0, multiplier, 64
                ) == tuple(expected)


def test_period_fixed_carries_preflight_and_digit_guards() -> None:
    source = [2, 3, 4, 5]
    assert octal_period_fixed_carries(source, 0, 3, 13) is None
    assert octal_period_fixed_carries(source, 0, 3, 14) is not None
    with pytest.raises(ValueError, match="digit"):
        octal_period_fixed_carries([1, 8], 0, 2, 64)
    with pytest.raises(ValueError, match="source"):
        octal_period_fixed_carries(source, 4, 2, 64)
