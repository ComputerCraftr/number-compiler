"""Independent physical and polynomial controls for selected reversal observations."""

from __future__ import annotations

from math import comb

import pytest

from number_compiler import (
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.api.reversal_phase import ReversalHermiteCoefficient
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)


def test_phase_masses_match_enumerated_selection() -> None:
    for horizon in (0, 1, 19, 31, 32, 33, 108):
        for required, forbidden in ((0, 0), (1, 6), (16, 2), (256, 1), (5, 128)):
            demand = LucasPhaseDemand(horizon, required, forbidden)
            selected = [
                tick
                for tick in range(required, horizon)
                if comb(tick, required) % 2 and tick & forbidden == 0
            ]
            for period in (4, 9, 18):
                counts = [
                    sum(tick % period == phase for tick in selected)
                    for phase in range(period)
                ]
                assert demand.masses(period, modulus=9) == tuple(
                    value % 9 for value in counts
                )
                assert demand.masses(period, cap=2) == tuple(
                    min(value, 2) for value in counts
                )


@pytest.mark.parametrize(
    ("query", "gain"),
    [
        (DoubleReverseTermQuery(34, seed=168), 2),
        (FiveReverseTermQuery(34, seed=196), 5),
        (ReverseAddTermQuery(34, seed=599), None),
    ],
)
def test_weighted_hermite_uses_literal_source_residues(
    query: DoubleReverseTermQuery | FiveReverseTermQuery | ReverseAddTermQuery,
    gain: int | None,
) -> None:
    horizon, required, forbidden = query.index, 3, 8
    polynomial = 0
    value = query.seed
    for tick in range(horizon):
        if comb(tick, required) % 2 and tick & forbidden == 0:
            polynomial ^= 1 << (tick - required + value % 9)
        reversed_value = int(str(value)[::-1])
        value = value + reversed_value if gain is None else gain * reversed_value
    modulus = 0b1001001
    while polynomial.bit_length() >= modulus.bit_length():
        polynomial ^= modulus << (polynomial.bit_length() - modulus.bit_length())
    result = NumberCompiler().project_reversal_phase(
        query, LucasPhaseDemand(horizon, required, forbidden), "harmonic"
    )
    assert isinstance(result, ReversalHermiteCoefficient)
    assert (
        sum(bit << index for index, bit in enumerate(result.coefficients)) == polynomial
    )


def test_selected_api_precedes_endpoint_projection(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def reject(*args: object) -> None:
        pytest.fail(f"selected phase opened the term projection: {args}")

    monkeypatch.setattr(NumberCompiler, "project", reject)
    compiler = NumberCompiler()
    horizon = 10**100
    seed_one = 1
    for _ in range(12):
        seed_one = 2 * int(str(seed_one)[::-1])
    # The checked C0 four-phase cycle grows by two through every full
    # rotation. This sums whole cycles with ordinary division.
    seed_one_change = (len(str(seed_one)) - 1 + 2 * ((horizon - 12) // 4)) % 9
    # Only ticks 0 and 1 are selected despite the large horizon.
    first_pair = LucasPhaseDemand(horizon, forbidden=((1 << horizon.bit_length()) - 2))
    for query, demand, channel, expected in (
        (
            DoubleReverseTermQuery(horizon, seed=1),
            LucasPhaseDemand(horizon),
            WidthChannel.WIDTH,
            seed_one_change,
        ),
        (FiveReverseTermQuery(horizon, seed=1000), first_pair, WidthChannel.WIDTH, 7),
        (ReverseAddTermQuery(horizon, seed=599), first_pair, WidthChannel.BIRTH, 1),
    ):
        result = compiler.project_reversal_phase(query, demand, channel)
        assert isinstance(result, SelectedWidth)
        assert result.residue_mod9 == expected
        assert result.physical_post_admission_steps == 0


def test_phase_options_fail_on_foreign_horizon_and_overlapping_masks() -> None:
    compiler = NumberCompiler()
    with pytest.raises(ValueError, match="horizon"):
        compiler.project_reversal_phase(
            DoubleReverseTermQuery(2, seed=1), LucasPhaseDemand(3)
        )
    with pytest.raises(ValueError, match="decimal"):
        compiler.project_reversal_phase(
            ReverseAddTermQuery(2, seed=1, base=2), LucasPhaseDemand(2)
        )
    with pytest.raises(ValueError, match="overlap"):
        LucasPhaseDemand(4, required=1, forbidden=1)
