"""Exercise ordinary radix reversal and its bounded public arithmetic."""

import pytest

from number_compiler.sequences.even_reverse.core import nth, step


def test_canonical_reversal_and_divisor_families() -> None:
    assert step(6, 6, 3, max_bits=128) == 3
    assert step(13, 14, 2, max_bits=128) == 26
    assert nth(1, 12, 6, 3, max_steps=12, max_bits=128) == int("143510424133", 6)


def test_power_of_two_samples() -> None:
    for k in range(2, 8):
        for t in range(1, 4 * k):
            assert nth(1, t, 2**k, 2, max_steps=t, max_bits=32) == 2 ** (
                1 + (t - 1) % k
            )


@pytest.mark.parametrize("args", [(0, 5, 2), (0, 6, 4), (True, 6, 3)])
def test_invalid_input(args: tuple[int, int, int]) -> None:
    with pytest.raises((TypeError, ValueError)):
        step(*args, max_bits=128)


def test_budget_refusals() -> None:
    with pytest.raises(ValueError, match="step budget"):
        nth(1, 2, 6, 3, max_steps=1, max_bits=100)
    with pytest.raises(ValueError, match="state bit budget"):
        nth(1, 1, 6, 3, max_steps=1, max_bits=1)
