"""Finite controls for the abstract octal common-tail carry proof."""

from math import isqrt

import pytest

pytestmark = pytest.mark.validation


def test_octal_adjacent_carry_exceptions() -> None:
    exceptions: list[tuple[int, int, int, int]] = []
    for digit in range(8):
        assert (2 * digit) // 8 == (2 * digit + 1) // 8
        for low in range(2):
            a = (3 * digit + low) // 8
            b = (3 * digit + low + 1) // 8
            if a != b:
                exceptions.append((low, digit, a, b))
    assert exceptions == [(1, 2, 0, 1), (0, 5, 1, 2)]


def test_persistent_52_25_and_breaking_digit() -> None:
    for period, pair in (((5, 2), (0, 1)), ((2, 5), (1, 2))):
        low, high = pair
        for index in range(200):
            digit = period[index % 2]
            low, high = (3 * digit + low) // 8, (3 * digit + high) // 8
            assert high == low + 1
        low, high = (3 * 0 + low) // 8, (3 * 0 + high) // 8
        assert low == high


def test_finite_irrational_prefix_carries_sync() -> None:
    places = 200
    encoded = isqrt(2 * 8 ** (2 * places))
    digits = [0] * places
    for index in range(places - 1, -1, -1):
        encoded, digits[index] = divmod(encoded, 8)
    for multiplier in (2, 3):
        for initial_low in range(multiplier):
            for initial_high in range(initial_low, multiplier):
                low, high = initial_low, initial_high
                first_sync = None
                for position, digit in enumerate(digits):
                    if low == high and first_sync is None:
                        first_sync = position
                    if first_sync is not None:
                        assert (multiplier * digit + low) % 8 == (
                            multiplier * digit + high
                        ) % 8
                    low = (multiplier * digit + low) // 8
                    high = (multiplier * digit + high) // 8
                assert first_sync is not None
