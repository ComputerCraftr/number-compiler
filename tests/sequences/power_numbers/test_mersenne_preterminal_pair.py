"""Independent controls for the explicitly acquired LL penultimate pair."""

from dataclasses import replace
from math import isqrt

import pytest

from devtools.experiments.power_numbers import mersenne_preterminal_pair as pair


def literal_lucas_lehmer(exponent: int) -> tuple[int, int]:
    modulus = (1 << exponent) - 1
    residue = 4
    for _ in range(exponent - 3):
        residue = (residue * residue - 2) % modulus
    return residue, (residue * residue - 2) % modulus


def test_pair_matches_literal_prime_exponent_controls() -> None:
    exponents = [
        n
        for n in range(3, 1025, 2)
        if all(n % d for d in range(3, isqrt(n) + 1, 2))
    ]
    assert len(exponents) == 171
    matches = 0
    for exponent in exponents:
        observed = pair.lucas_lehmer_pair_reference(
            exponent, max_source_squarings=exponent - 3
        )
        source, terminal = literal_lucas_lehmer(exponent)
        modulus = (1 << exponent) - 1
        assert observed.penultimate_residue == source
        assert observed.positive_root**2 % modulus == 2
        assert observed.negative_root**2 % modulus == 2
        assert observed.passes == (terminal == 0)
        assert observed.source_squarings == exponent - 3
        assert observed.reference_only
        matches += observed.passes
    assert matches == 13


def test_composite_ring_has_other_square_roots() -> None:
    modulus = (1 << 11) - 1
    roots = [value for value in range(modulus) if value * value % modulus == 2]
    assert roots == [64, 915, 1132, 1983]
    result = pair.lucas_lehmer_pair_reference(11, max_source_squarings=8)
    assert (result.positive_root, result.negative_root) == (64, 1983)
    assert not result.passes


@pytest.mark.parametrize("exponent", [True, -1, 2, 4, 9, 1 << 64])
def test_pair_rejects_invalid_exponent(exponent: int) -> None:
    with pytest.raises(ValueError, match="exponent"):
        pair.lucas_lehmer_pair_reference(exponent, max_source_squarings=100)


@pytest.mark.parametrize("budget", [True, -1, 7])
def test_pair_refuses_invalid_or_insufficient_acquisition(budget: int) -> None:
    with pytest.raises(ValueError, match="max_source_squarings"):
        pair.lucas_lehmer_pair_reference(11, max_source_squarings=budget)


@pytest.mark.parametrize(
    "changes",
    [
        {"family": "fermat"},
        {"parameter": 13},
        {"steps": 7},
        {"source": 5},
        {"value": 2047},
        {"nonlinear_squarings": 7},
    ],
)
def test_pair_checks_acquired_source_metadata(
    monkeypatch: pytest.MonkeyPatch, changes: dict[str, object]
) -> None:
    original = pair.apply_special_power_reference

    def wrong_source(*args: object, **kwargs: object) -> object:
        result = original(*args, **kwargs)
        return replace(result, **changes)

    monkeypatch.setattr(pair, "apply_special_power_reference", wrong_source)
    with pytest.raises(ValueError, match="inconsistent"):
        pair.lucas_lehmer_pair_reference(11, max_source_squarings=8)
