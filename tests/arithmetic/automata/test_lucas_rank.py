"""Independent rank and finite Cauchy controls."""

from functools import partial
from random import Random
from unittest.mock import patch

from number_compiler.arithmetic.automata.hasse_phase import LucasPhaseDemand
from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    first_masked_coordinate,
)
from number_compiler.arithmetic.automata.pointed_cauchy import CauchyPlan


def test_masked_rank_and_low_residues() -> None:
    rng = Random(83)
    for _ in range(600):
        free = rng.randrange(256)
        fixed = rng.randrange(256) & ~free
        stop = rng.randrange(300)
        face = MaskedFace(free, fixed)
        values = [x for x in range(stop) if x & ~free == fixed]
        assert face.rank(stop) == len(values)
        assert first_masked_coordinate(free, fixed, stop) == next(
            (x for x in range(stop, 256) if x & ~free == fixed), None
        )
        for period in (1, 2, 4, 8, 16, 32):
            assert face.low_residue_masses(stop, period) == tuple(
                sum(x % period == r for x in values) for r in range(period)
            )


def test_astronomical_phase_and_suffix_guards() -> None:
    stop = (1 << 4095) - 7
    demand = LucasPhaseDemand(stop)
    for period in (1, 2, 4, 8, 16, 32):
        expected = tuple((stop + period - 1 - r) // period for r in range(period))
        assert demand.masses(period, modulus=9) == tuple(v % 9 for v in expected)
        assert demand.masses(period, cap=3) == tuple(min(v, 3) for v in expected)
    demand = LucasPhaseDemand(1 << 4095, forbidden=((1 << 4095) - 1) ^ 3)
    with patch.object(
        LucasPhaseDemand, "masses", side_effect=AssertionError("phase sweep")
    ):
        assert demand.has_selection_at_or_after(2)
        assert not demand.has_selection_at_or_after(4)


def _evaluate_polynomial(
    values: tuple[int, ...], w: int, modulus: int
) -> tuple[int, ...]:
    return (sum(c * pow(w, i, modulus) for i, c in enumerate(values)) % modulus,)


def test_normalized_broad_cauchy_apertures() -> None:
    rng = Random(727)
    for prime in (2, 3, 5):
        for gap in (4, 8, 15, 32, 64, 255):
            values = tuple(rng.randrange(-100, 100) for _ in range(gap + 1))
            plan = CauchyPlan.issue(16, 16 + gap, prime, 7, lambda _n: None)
            assert plan.lift == 0
            actual = plan.recover(
                partial(_evaluate_polynomial, values),
                lambda _n: None,
            )
            assert actual == (sum(values) % prime**7,)
    plan = CauchyPlan.issue(10, 265, 2, 1, lambda _n: None)
    assert len(plan.nodes) == 1
