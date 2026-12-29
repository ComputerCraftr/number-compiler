"""Exercise the installed finite Y1 CF readout."""

import json
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture
from tests.support.radix_physical_cut import (
    coprime_geometries,
    enclosed_real_cut,
    literal_period_four_cut,
    literal_rational_two_tick_cut,
    literal_sqrt2_cut,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_y1_cf(mode: Literal["native", "pure"]) -> None:
    fixture = Path(__file__).with_name("installed_y1_cf_fixture.py")
    run_installed_wheel_fixture(fixture, mode)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_physical_cuts(mode: Literal["native", "pure"]) -> None:
    cases: list[list[int]] = []
    for radix, multiplier in coprime_geometries():
        _, width, digits = literal_sqrt2_cut(radix, multiplier, 8)
        _, first_width, rational = literal_period_four_cut(radix, multiplier)
        cases.append([radix, multiplier, width, *digits, first_width, *rational])
    fixture = Path(__file__).with_name("installed_y1_cf_fixture.py")
    run_installed_wheel_fixture(
        fixture, mode, "physical-matrix", input_text=json.dumps(cases)
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_finite_rational_cuts(mode: Literal["native", "pure"]) -> None:
    cut = 5
    cases: list[list[int | str | list[int]]] = []
    for radix, multiplier in coprime_geometries():
        for label, source in (
            ("mixed", Fraction(1, radix * (radix + 1))),
            ("terminating", Fraction(1, radix)),
            ("zero", Fraction(0)),
            ("decrease", Fraction(radix - 1)),
            ("short", Fraction(1, radix ** (cut + 1))),
        ):
            source_width, first_width, coefficients = literal_rational_two_tick_cut(
                source, radix, multiplier, cut
            )
            if label == "mixed":
                assert source_width == 0 and first_width == 1
            elif label == "decrease":
                assert source_width == 1 and first_width == 0
            else:
                assert source_width == first_width == 0
            cases.append(
                [
                    radix,
                    multiplier,
                    label,
                    source.numerator,
                    source.denominator,
                    source_width,
                    first_width,
                    coefficients,
                ]
            )
    assert len(cases) == 320
    fixture = Path(__file__).with_name("installed_y1_cf_fixture.py")
    run_installed_wheel_fixture(
        fixture, mode, "finite-matrix", input_text=json.dumps(cases)
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_rational_phase_cuts(mode: Literal["native", "pure"]) -> None:
    """The eventual phase bracket contains the exact two-tick cut."""
    cut = 13
    cases: list[list[int | list[int]]] = []
    for radix, multiplier in coprime_geometries():
        source = Fraction(1, radix * (radix**2 + 1))
        source_width, first_width, coefficients = literal_rational_two_tick_cut(
            source, radix, multiplier, cut
        )
        assert source_width == 0 and first_width == 1
        cases.append(
            [radix, multiplier, source.numerator, source.denominator, coefficients]
        )
    assert len(cases) == 64
    fixture = Path(__file__).with_name("installed_y1_cf_fixture.py")
    run_installed_wheel_fixture(
        fixture, mode, "phase-matrix", input_text=json.dumps(cases)
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_marked_real_cuts(mode: Literal["native", "pure"]) -> None:
    """Compare exact marked cuts with an independent fixed-width oracle."""
    cases: list[list[int | str | list[int]]] = []
    for cut in (180, 186, 193):
        scale = 10**cut
        floor = isqrt(2 * scale * scale)
        assert floor * floor < 2 * scale * scale < (floor + 1) ** 2
        source_width, first_width, coefficients = literal_rational_two_tick_cut(
            Fraction(floor, scale), 10, 2, cut
        )
        cases.append(
            [
                "2rev10",
                "sqrt(2)",
                10,
                2,
                cut,
                source_width,
                first_width,
                coefficients[:2],
            ]
        )
    for seed, radix, multiplier in (
        ("pi", 10, 3),
        ("e", 10, 3),
        ("phi", 7, 3),
        ("sqrt(1/2)", 5, 2),
    ):
        cut = 5
        source_width, first_width, coefficients = enclosed_real_cut(
            "half-root" if seed == "sqrt(1/2)" else seed, radix, multiplier, cut
        )
        cases.append(
            [
                "coprime-reverse-cut",
                seed,
                radix,
                multiplier,
                cut,
                source_width,
                first_width,
                coefficients[:2],
            ]
        )
    assert len(cases) == 7
    fixture = Path(__file__).with_name("installed_y1_cf_fixture.py")
    run_installed_wheel_fixture(
        fixture, mode, "marked-real-matrix", input_text=json.dumps(cases)
    )
