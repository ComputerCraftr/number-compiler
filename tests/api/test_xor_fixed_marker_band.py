"""Fixed-marker two-step bands use a checked lower-carry interval."""

import json
from fractions import Fraction
from math import isqrt

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed


def finite_sheet_reference(
    value: Fraction,
    multiplier: int,
    start: int,
    count: int,
    *,
    marker_width: int | None = None,
    incoming: int = 0,
    places: int = 128,
) -> tuple[int, ...]:
    """Literal checked prefix with an explicit lower second-product inlet."""
    whole = value.numerator // value.denominator
    source_width = (whole.bit_length() + 2) // 3
    width = source_width if marker_width is None else marker_width
    assert 0 <= incoming < multiplier and start >= -places
    assert width - start - count >= -places
    scaled = value.numerator * 8**places // value.denominator
    source: dict[int, int] = {}
    for exponent in range(-places, source_width):
        scaled, source[exponent] = divmod(scaled, 8)
    assert scaled == 0
    first_product: dict[int, int] = {}
    carry = 0
    # Beyond this computed upper position the source tail is unknown.
    for position in range(width - source_width, width + places):
        carry, first_product[position] = divmod(
            multiplier * source.get(width - 1 - position, 0) + carry, 8
        )

    def first_xor(exponent: int) -> int:
        return source.get(exponent, 0) ^ first_product.get(exponent, 0)

    carry = incoming
    output: dict[int, int] = {}
    for position in range(-places, start + count):
        carry, digit = divmod(multiplier * first_xor(width - 1 - position) + carry, 8)
        if position >= start:
            output[position] = first_xor(position) ^ digit
    return tuple(output[position] for position in range(start, start + count))


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("source", (Fraction(1, 7), Fraction(8, 7)))
@pytest.mark.parametrize("start", (-4, 0, 3))
def test_rational_band_matches_independent_finite_sheet(
    multiplier: int, source: Fraction, start: int
) -> None:
    band = NumberCompiler(shared_cache=False).xor_fixed_marker_band(
        source, multiplier, start, 6, max_tail_digits=64
    )
    assert band.digits == finite_sheet_reference(source, multiplier, start, 6)
    assert 1 <= band.carry_refinement_digits <= 64


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("start", (-6, 0, 4))
def test_sqrt_band_matches_independent_finite_sheet(
    multiplier: int, start: int
) -> None:
    approximation = Fraction(isqrt(2 * 8**256), 8**128)
    band = NumberCompiler(shared_cache=False).xor_fixed_marker_band(
        RootSeed(2, Fraction(2)),
        multiplier,
        start,
        8,
        max_state_bits=8192,
        max_tail_digits=64,
    )
    assert band.digits == finite_sheet_reference(approximation, multiplier, start, 8)


def test_exceptional_period_and_unresolved_carry_refuse() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for source in (Fraction(1, 3), Fraction(2, 3), Fraction(1, 6)):
        with pytest.raises(ValueError, match="52/25"):
            compiler.xor_fixed_marker_band(source, 3, 0, 3)
    with pytest.raises(BudgetExhausted, match="lower carry"):
        compiler.xor_fixed_marker_band(Fraction(1, 13), 2, -2, 2, max_tail_digits=2)
    assert (
        compiler.xor_fixed_marker_band(
            Fraction(1, 13), 2, -2, 2, max_tail_digits=3
        ).carry_refinement_digits
        == 3
    )
    with pytest.raises(ValueError, match="dynamic-width"):
        compiler.xor_fixed_marker_band(Fraction(2), 2, 0, 2)


def test_fixed_marker_cli_is_band_only_and_checks_caps(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = [
        "xor2rev8",
        "--seed",
        "sqrt(2)",
        "--nth",
        "2",
        "--spatial-band-start",
        "-3",
        "--spatial-band-count",
        "6",
        "--format",
        "json",
    ]
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    band = packet["info"]["spatial.digit-band"]
    assert band["start"] == -3
    assert len(band["digits"]) == 6
    assert main([*args, "--xor-max-cut-work", "1"], shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"


def test_root_prefix_is_demanded_not_tail_limit_sized(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse.radix_window import integer_root
    from number_compiler.sequences.xor_rev8 import fixed_marker_band as module

    original = integer_root
    sizes: list[int] = []

    def observed(value: int, degree: int) -> int:
        sizes.append(value.bit_length())
        return original(value, degree)

    monkeypatch.setattr(module, "integer_root", observed)
    compiler = NumberCompiler(shared_cache=False)
    first = compiler.xor_fixed_marker_band(
        RootSeed(2, Fraction(2)), 2, 0, 2, max_tail_digits=8
    )
    first_sizes = tuple(sizes)
    sizes.clear()
    second = compiler.xor_fixed_marker_band(
        RootSeed(2, Fraction(2)), 2, 0, 2, max_tail_digits=512
    )
    assert first == second
    assert tuple(sizes) == first_sizes


def test_closed_carry_interval_keeps_boundary_side() -> None:
    from number_compiler.sequences.xor_rev8.fixed_marker_band import (
        closed_carry_interval,
    )

    for multiplier in (2, 3):
        for digits in range(1, 4):
            denominator = 8**digits
            for prefix in range(denominator):
                low, high = closed_carry_interval(prefix, denominator, multiplier)
                for tail in range(17):
                    actual = multiplier * (prefix * 16 + tail) // (denominator * 16)
                    assert low <= actual <= high
                    if low == high:
                        assert actual == low
    assert closed_carry_interval(5, 8, 2) == (1, 1)
    assert closed_carry_interval(7, 8, 3) == (2, 3)
    with pytest.raises(BudgetExhausted):
        closed_carry_interval(7, 8, 3, max_state_bits=4)
    assert closed_carry_interval(7, 8, 3, max_state_bits=5) == (2, 3)


def test_source_work_refuses_before_opening_digit_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.xor_rev8 import fixed_marker_band as module

    def forbidden(*_args: object, **_kwargs: object) -> int:
        pytest.fail("over-budget query opened a source digit owner")

    monkeypatch.setattr(module, "integer_root", forbidden)
    monkeypatch.setattr(module, "exact_root", forbidden)
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            RootSeed(2, Fraction(2)), 2, 0, 1, max_work=1
        )


@pytest.mark.parametrize(
    "field",
    (
        "whole_lsd",
        "fraction_msd",
        "first_product_lsd",
        "lower_prefix_msd",
        "band_pairs",
        "output",
        "incoming",
    ),
)
def test_checked_band_rejects_each_mutated_witness_field(
    monkeypatch: pytest.MonkeyPatch, field: str
) -> None:
    from collections.abc import Callable
    from dataclasses import replace

    from number_compiler.sequences.xor_rev8 import fixed_marker_band as module
    from number_compiler.sequences.xor_rev8.fixed_marker_check import (
        FixedMarkerWitness,
        check_fixed_marker_witness,
    )

    original = check_fixed_marker_witness

    def corrupt(
        source: Fraction | RootSeed,
        multiplier: int,
        start: int,
        count: int,
        witness: FixedMarkerWitness,
        *,
        max_state_bits: int,
        max_tail_digits: int,
        charge: Callable[[int], None],
    ) -> None:
        value = getattr(witness, field)
        if field == "incoming":
            altered = (value + 1) % multiplier
        elif field == "band_pairs":
            first, second = value[0]
            altered = (((first + 1) % 8, second), *value[1:])
        else:
            assert value
            altered = ((value[0] + 1) % 8, *value[1:])
        original(
            source,
            multiplier,
            start,
            count,
            replace(witness, **{field: altered}),
            max_state_bits=max_state_bits,
            max_tail_digits=max_tail_digits,
            charge=charge,
        )

    monkeypatch.setattr(module, "check_fixed_marker_witness", corrupt)
    with pytest.raises((ValueError, TypeError)):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            Fraction(8, 7), 2, -2, 6, max_state_bits=8192, max_tail_digits=64
        )
    if field == "output":
        assert (
            main(
                [
                    "xor2rev8",
                    "--seed",
                    "8/7",
                    "--nth",
                    "2",
                    "--spatial-band-start",
                    "-3",
                    "--spatial-band-count",
                    "6",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 2
        )


@pytest.mark.parametrize(
    ("source", "expected_width"),
    (
        (Fraction(1, 8), 0),
        (Fraction(63, 8), 1),
        (Fraction(65, 8), 2),
        (Fraction(513, 8), 3),
    ),
)
def test_fixed_marker_width_zero_and_power_boundaries(
    source: Fraction, expected_width: int
) -> None:
    result = NumberCompiler(shared_cache=False).xor_fixed_marker_band(
        source, 2, -1, 3, max_state_bits=8192
    )
    assert result.integer_width == expected_width


def test_cli_matches_small_witness_projection(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    from collections.abc import Callable

    from number_compiler.sequences.xor_rev8 import fixed_marker_band as module
    from number_compiler.sequences.xor_rev8.fixed_marker_check import (
        FixedMarkerWitness,
        check_fixed_marker_witness,
    )

    captured: list[FixedMarkerWitness] = []

    def observe(
        source: Fraction | RootSeed,
        multiplier: int,
        start: int,
        count: int,
        witness: FixedMarkerWitness,
        *,
        max_state_bits: int,
        max_tail_digits: int,
        charge: Callable[[int], None],
    ) -> None:
        check_fixed_marker_witness(
            source,
            multiplier,
            start,
            count,
            witness,
            max_state_bits=max_state_bits,
            max_tail_digits=max_tail_digits,
            charge=charge,
        )
        captured.append(witness)

    monkeypatch.setattr(module, "check_fixed_marker_witness", observe)
    assert (
        main(
            [
                "xor2rev8",
                "--seed",
                "8/7",
                "--nth",
                "2",
                "--spatial-band-start",
                "0",
                "--spatial-band-count",
                "3",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    band = packet["info"]["spatial.digit-band"]
    assert (band["start"], band["digits"]) == (0, [5, 5, 5])
    assert captured == [
        FixedMarkerWitness(
            (1,),
            (1, 1, 1),
            (2, 2, 2, 2),
            (2,),
            ((1, 2), (1, 2), (3, 3)),
            (5, 5, 5),
            0,
        )
    ]


def test_oversized_integer_anchor_refuses_before_digit_allocation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import builtins

    from number_compiler.sequences.xor_rev8 import fixed_marker_band as module

    def checked_divmod(value: int, divisor: int) -> tuple[int, int]:
        if divisor == 8:
            pytest.fail("oversized integer anchor opened its octal digit list")
        return builtins.divmod(value, divisor)

    monkeypatch.setattr(module, "divmod", checked_divmod, raising=False)
    with pytest.raises(BudgetExhausted, match="integer width"):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            Fraction(8**4097, 7), 2, 0, 1, max_state_bits=16384, max_work=10**9
        )


def test_changed_rational_marker_refuses_physically_different_continuation() -> None:
    compiler = NumberCompiler(shared_cache=False)
    initial = compiler.xor_real(Fraction(1, 7), 3, max_steps=4, max_work=100_000_000)
    shifted = initial.next_rational()
    assert shifted == Fraction(52, 7)
    old_width = (5, 5, 5, 2, 7, 1, 0, 0)
    new_width = (5, 5, 5, 2, 5, 2, 0, 0)
    # All legal inlets agree after the finite cut, so neither result depends
    # on an assumed phase for the unobserved second-product tail.
    for inlet in range(3):
        assert (
            finite_sheet_reference(
                shifted, 3, -4, 8, marker_width=0, incoming=inlet, places=12
            )
            == old_width
        )
        assert (
            finite_sheet_reference(
                shifted, 3, -4, 8, marker_width=1, incoming=inlet, places=12
            )
            == new_width
        )
    assert compiler.xor_real(shifted, 3).band(-4, 8).digits == new_width
    with pytest.raises(ValueError, match="changed the fixed marker"):
        initial.advance_rational(2)
