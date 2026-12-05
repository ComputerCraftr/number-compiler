"""Check shared raw/correction cuts against independent exact products."""

from collections.abc import Callable

import pytest

from number_compiler.arithmetic.carry import five_factor_cut as cuts
from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from tests.support.private_attributes import private_test_attribute


def test_cut_across_five_primary_transient_with_signed_correction() -> None:
    for depth in range(1, 12):
        modulus = 10**depth
        for exponent in (0, depth - 1, depth, depth + 1, depth + 25):
            assert cuts.five_power_cut(exponent, depth) == 5**exponent % modulus
            for source, correction in ((0, 1), (13, -6), (1, 150), (-3, 8), (21, 0)):
                raw = 15**exponent * source % modulus
                assert cuts.paired_five_factor_cut(
                    exponent, depth, source, correction
                ) == (raw, (raw - 5**exponent * correction) % modulus)


def test_narrow_settled_cuts_reduce_the_huge_exponent_before_powering(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    exponent = (1 << 4096) + 1
    calls: list[tuple[int, int, int]] = []

    def reduced_power(base: int, power: int, ring: int) -> int:
        calls.append((base, power, ring))
        return pow(base, power, ring)

    monkeypatch.setattr(cuts, "pow", reduced_power, raising=False)
    for depth in (0, 1, 2):
        modulus = 10**depth
        raw = 13 * pow(15, exponent, modulus) % modulus
        assert cuts.five_power_cut(exponent, depth) == pow(5, exponent, modulus)
        assert cuts.paired_five_factor_cut(exponent, depth, 13, -6) == (
            raw,
            (raw + 6 * pow(5, exponent, modulus)) % modulus,
        )
    assert calls == [(3, 1, 4)]


def test_settled_cut_uses_each_unit_phase_once_in_the_reduced_ring(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    exponent, depth = (1 << 4096) + 57, 127
    modulus = 10**depth
    expected_raw = 33 * pow(15, exponent, modulus) % modulus
    expected = (
        expected_raw,
        (expected_raw - 251 * pow(5, exponent, modulus)) % modulus,
    )
    calls: list[tuple[int, int, int]] = []

    def reduced_power(base: int, power: int, ring: int) -> int:
        calls.append((base, power, ring))
        return pow(base, power, ring)

    monkeypatch.setattr(cuts, "pow", reduced_power, raising=False)
    assert cuts.paired_five_factor_cut(exponent, depth, 33, 251) == expected
    five_phase = (exponent - depth) % (1 << (depth - 2))
    assert calls == [(5, five_phase, 1 << depth), (3, 57, 1 << depth)]
    calls.clear()
    assert cuts.five_power_cut(exponent, depth) == pow(5, exponent, modulus)
    assert calls == [(5, five_phase, 1 << depth)]


def test_combined_cut_reuses_unit_phase_at_distinct_decimal_widths(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def load_factor() -> Callable[[int, int], object]:
        factor = private_test_attribute(cuts, "_five_factor")
        assert callable(factor)
        return factor

    original = load_factor()
    factorizations: list[tuple[int, int]] = []

    def counted(exponent: int, depth: int) -> tuple[int, int, int]:
        factorizations.append((exponent, depth))
        result = original(exponent, depth)
        assert is_object_tuple(result) and len(result) == 3
        first, second, third = result
        assert (
            isinstance(first, int)
            and isinstance(second, int)
            and isinstance(third, int)
        )
        return first, second, third

    monkeypatch.setattr(cuts, "_five_factor", counted)
    for depth in (1, 2, 3, 8, 21):
        for exponent in (0, 1, depth - 1, depth, depth + 11, (1 << 300) + 17):
            for source, correction in ((0, -1), (8, 25), (11, -6), (1, 0)):
                modulus = 10**depth
                unit = pow(15, exponent, modulus)
                expected_raw = unit * source % modulus
                expected_physical = (
                    expected_raw - pow(5, exponent, modulus) * correction
                ) % modulus
                before = len(factorizations)
                raw, physical, clock = cuts.paired_five_factor_cut_with_unit(
                    exponent, depth, source, correction, 3
                )
                assert (raw, physical, clock) == (
                    expected_raw,
                    expected_physical,
                    pow(15, exponent, 1000),
                )
                assert factorizations[before:] == [(exponent, max(depth, 3))]
