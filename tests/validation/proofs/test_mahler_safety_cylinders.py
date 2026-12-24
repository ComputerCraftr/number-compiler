"""Bounded independent checks of the formal fractional-safety certificates.

Direct real-rational multiplication is independent of the ceiling source
recurrence used to construct the certified interval bounds. Isabelle, not
these samples, supplies the universal statements.
"""

from fractions import Fraction

import pytest


def _interval(residue: int) -> tuple[Fraction, Fraction]:
    """Fold the integer bounds; the direct rational oracle below is independent."""
    value = residue
    lower, upper = 0, 729
    for tick in range(7):
        scale = 2**tick * 3 ** (6 - tick)
        lower = max(lower, scale * (2 * value) - 1458 * residue)
        upper = min(upper, scale * (2 * value + 1) - 1458 * residue)
        value = (3 * value + 1) // 2
    return Fraction(lower, 1458), Fraction(upper, 1458)


def _safe(value: Fraction, steps: int) -> bool:
    for _ in range(steps + 1):
        if value - value.numerator // value.denominator >= Fraction(1, 2):
            return False
        value *= Fraction(3, 2)
    return True


def test_certificate_inventory_and_survivors() -> None:
    survivors = {r for r in range(64) if _interval(r)[0] < _interval(r)[1]}
    assert survivors == {
        0,
        4,
        6,
        9,
        13,
        14,
        16,
        20,
        21,
        24,
        30,
        32,
        37,
        45,
        46,
        52,
        53,
        56,
    }
    boundary = {9, 13, 45}
    assert boundary <= survivors
    assert len(survivors - boundary) == 15
    assert len(set(range(64)) - survivors) == 46


@pytest.mark.parametrize("residue", range(64))
def test_interval_endpoints_and_high_fibers(residue: int) -> None:
    lower, upper = _interval(residue)
    epsilon = Fraction(1, 2**20)
    samples = {
        Fraction(0),
        Fraction(1, 2) - epsilon,
        lower - epsilon,
        lower,
        lower + epsilon,
        upper - epsilon,
        upper,
        upper + epsilon,
        (lower + upper) / 2,
    }
    for fraction in samples:
        if 0 <= fraction < Fraction(1, 2):
            for high in (0, 1, 63, 2**80 + 1):
                assert _safe(residue + 64 * high + fraction, 6) == (
                    lower <= fraction < upper
                )


def test_intermediate_ticks_and_strict_upper_endpoint_matter() -> None:
    candidate = Fraction(2) + Fraction(3, 8)
    terminal = candidate * Fraction(3, 2) ** 6
    assert terminal - terminal.numerator // terminal.denominator < Fraction(1, 2)
    assert not _safe(candidate, 6)
    assert _safe(Fraction(4) + Fraction(52, 243), 6)
    assert not _safe(Fraction(4) + Fraction(2, 9), 6)
    assert not _safe(Fraction(4 + 64) + Fraction(2, 9), 6)


def test_fractional_failure_does_not_mean_ledger_failure() -> None:
    assert not _safe(Fraction(7), 2)
    value, ledger = 8, 0
    observed = [ledger]
    for _ in range(2):
        ledger += 2 if value % 2 == 0 else -1
        value += value // 2
        observed.append(ledger)
    assert observed == [0, 2, 4]
