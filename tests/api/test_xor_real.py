"""Real XOR observations remain checked and distinct from integer cuts."""

import json
from dataclasses import replace
from fractions import Fraction
from math import isqrt
from unittest.mock import patch

import pytest

from number_compiler.api import NumberCompiler, PiOffset, XorRealValue
from number_compiler.api.cli import main
from number_compiler.arithmetic.fields.certified_pi import pi_scaled_floor
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band as marker_owner
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
)
from tests.api.test_xor_fixed_marker_band import finite_sheet_reference


def _independent_pi_bounds(terms: int) -> tuple[Fraction, Fraction]:
    def atan_bounds(q: int) -> tuple[Fraction, Fraction]:
        total = sum(
            (Fraction((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(terms)),
            Fraction(0),
        )
        next_term = Fraction((-1) ** terms, (2 * terms + 1) * q ** (2 * terms + 1))
        return min(total, total + next_term), max(total, total + next_term)

    lo5, hi5 = atan_bounds(5)
    lo239, hi239 = atan_bounds(239)
    return 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239


def octal_window_reference_source(seed: str) -> Fraction:
    """Independent 128-place source prefixes for short spatial window checks."""
    if seed == "1/7":
        return Fraction(1, 7)
    if seed == "sqrt(2)":
        return Fraction(isqrt(2 * 8**256), 8**128)
    assert seed == "120+pi"
    low, high = _independent_pi_bounds(150)
    assert int(low * 8**128) == int(high * 8**128)
    return 120 + low


def test_pi_prefix_is_bracketed_without_floats() -> None:
    assert pi_scaled_floor(PiOffset(997), 0, 4096, lambda _: None, radix=10) == 1000
    low, high = _independent_pi_bounds(56)
    for radix in (6, 8, 10, 14):
        for digits in (0, 1, 8, 24, 48):
            scale = radix**digits
            lower = ((120 + low) * scale).__floor__()
            upper = ((120 + high) * scale).__floor__()
            assert lower == upper
            assert (
                pi_scaled_floor(
                    PiOffset(120), digits, 4096, lambda _: None, radix=radix
                )
                == lower
            )
    with pytest.raises(BudgetExhausted):
        pi_scaled_floor(PiOffset(120), 24, 8, lambda _: None)


@pytest.mark.parametrize(
    ("multiplier", "product", "lower", "pairs", "output", "incoming"),
    [
        (2, (2, 6, 7, 2), (2,), ((1, 6),), (5,), 0),
        (3, (3, 5, 3, 4), (4,), ((0, 2),), (7,), 1),
    ],
)
def test_pi_fixed_marker_captured_witness(
    multiplier: int,
    product: tuple[int, ...],
    lower: tuple[int, ...],
    pairs: tuple[tuple[int, int], ...],
    output: tuple[int, ...],
    incoming: int,
) -> None:
    source = PiOffset(120)
    with patch.object(
        marker_owner, "check_fixed_marker_witness", wraps=check_fixed_marker_witness
    ) as checked:
        band = NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            source, multiplier, 0, 1
        )
    assert checked.call_count == 1
    witness = checked.call_args.args[4]
    assert witness == FixedMarkerWitness(
        (3, 7, 1), (1, 1, 0, 3, 7, 5, 5, 2), product, lower, pairs, output, incoming
    )
    assert band.digits == output
    for altered in (
        replace(witness, whole_lsd=(1, 7, 3)),
        replace(witness, fraction_msd=(1, 1, 0, 3, 7, 5, 5, 3)),
    ):
        with pytest.raises(ValueError, match="pi prefix mismatch"):
            check_fixed_marker_witness(
                source,
                multiplier,
                0,
                1,
                altered,
                max_state_bits=4096,
                max_tail_digits=512,
                charge=lambda _: None,
            )


@pytest.mark.parametrize(
    ("multiplier", "integer", "fraction", "zero_from"),
    [
        (2, 277, "551633205051367512517517", 3),
        (3, 3751, "400656605402166551234270", 4),
    ],
)
def test_pi_real_oracle_checks_carries_and_integer_marker(
    multiplier: int, integer: int, fraction: str, zero_from: int
) -> None:
    value = NumberCompiler(shared_cache=False).xor_real(PiOffset(120), multiplier)
    assert isinstance(value, XorRealValue)
    high = value.high_support()
    assert high.integer_component == high.floor_value == integer
    assert high.zero_from_exponent == zero_from
    assert "".join(map(str, high.fractional_msd)) == fraction
    assert value.digit(-1) == int(fraction[0])
    assert value.digit(zero_from) == 0
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).xor_real(
            PiOffset(120), multiplier, max_work=10
        ).high_support()


@pytest.mark.parametrize("multiplier", (2, 3))
def test_nonzero_integer_part_is_not_reflected_before_source_binding(
    multiplier: int,
) -> None:
    real = Fraction(83 * 7 + 1, 7)  # integer octal 123, not octal 321
    reversed_integer = Fraction(209 * 7 + 1, 7)
    oracle = NumberCompiler(shared_cache=False).xor_real(real, multiplier)
    observed = oracle.band(-8, 16).digits
    assert observed == finite_sheet_reference(real, multiplier, -8, 16)
    assert observed != finite_sheet_reference(reversed_integer, multiplier, -8, 16)
    root = RootSeed(2, Fraction(83 * 83 + 2))
    approximation = Fraction(isqrt((83 * 83 + 2) * 8**256), 8**128)
    assert NumberCompiler(shared_cache=False).xor_real(root, multiplier).band(
        -8, 16
    ).digits == finite_sheet_reference(approximation, multiplier, -8, 16)


def pi_radix_reference(
    radix: int, multiplier: int, start: int, count: int, offset: int = 120
) -> list[int]:
    low, high = _independent_pi_bounds(56)
    return enclosed_radix_reference(
        radix, multiplier, start, count, offset + low, offset + high
    )


def enclosed_radix_reference(
    radix: int, multiplier: int, start: int, count: int, low: Fraction, high: Fraction
) -> list[int]:
    exponent = start + count
    assert exponent >= 0
    lower = (low * radix**exponent).__floor__()
    assert lower == (high * radix**exponent).__floor__()
    row = [0] * (count + 2)
    for index in range(len(row) - 1, -1, -1):
        lower, row[index] = divmod(lower, radix)
    first = [
        multiplier * row[i] % radix + multiplier * row[i - 1] // radix
        for i in range(1, len(row))
    ]
    return [
        multiplier * first[i] % radix + multiplier * first[i + 1] // radix
        for i in range(len(first) - 1)
    ]


@pytest.mark.parametrize(
    ("family", "radix", "multiplier", "integer"),
    (
        ("2rev10", 10, 2, 492),
        ("5rev10", 10, 5, 2533),
        ("2rev6", 6, 2, 60),
        ("3rev6", 6, 3, 354),
        ("2rev14", 14, 2, 74),
    ),
)
def test_pi_radix_cli_uses_enclosed_source_and_preserves_valuation(
    family: str,
    radix: int,
    multiplier: int,
    integer: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = [family, "--seed", "120+pi", "--nth", "2", "--format", "json"]
    assert main(args, shared_cache=False) == 0
    band = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    start, digits = band["start"], band["digits"]
    assert start < 0 and start + len(digits) > 8
    assert digits == pi_radix_reference(radix, multiplier, start, len(digits))
    whole = 0
    for digit in digits[: 1 - start]:
        whole = radix * whole + digit
    assert whole == integer
    flags = (
        [
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "8",
        ]
        if family == "2rev10"
        else ["--spatial-band-start", "0", "--spatial-band-count", "8"]
    )
    assert main([*args, *flags], shared_cache=False) == 0
    explicit = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    assert explicit["digits"] == pi_radix_reference(radix, multiplier, 0, 8)
    assert (
        main(
            [family, "--seed", "120+pi", "--nth", "3", "--format", "json"],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()
    for more in (["--max-steps", "1"], ["--max-state-bits", "8"]):
        assert main([*args, *more], shared_cache=False) == 2
        capsys.readouterr()
    if family != "2rev10":
        assert main([*args, "--max-radix-work", "1"], shared_cache=False) == 2
        capsys.readouterr()


def test_pi_negative_window_does_not_allocate_a_huge_power() -> None:
    from number_compiler.arithmetic.contracts.family_identity import FamilyId

    compiler = NumberCompiler(shared_cache=False)
    assert compiler.root_reverse_band(
        PiOffset(120), 1, 2, -1000000, 1, FamilyId.TWO_REVERSE_SIX
    ) == (0,)


def test_pi_finite_cut_and_exceptional_three_refuse(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "xor2rev8",
                "--seed",
                "120+pi",
                "--nth",
                "2",
                "--xor-cut-places",
                "2",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 2
    )
    assert "finite XOR cutoff requires" in capsys.readouterr().err
    with pytest.raises(ValueError, match="52/25"):
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 3), 3).high_support()
    assert (
        main(
            ["xor2rev8", "--seed", "120+pi", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["floor"] == "277"


@pytest.mark.parametrize("family", ("xor2rev8", "xor3rev8"))
def test_integer_root_and_fraction_keep_dynamic_width(
    family: str, capsys: pytest.CaptureFixture[str]
) -> None:
    packets: list[dict[str, object]] = []
    for seed in ("2", "2/1", "sqrt(4)"):
        assert (
            main(
                [family, "--seed", seed, "--nth", "2", "--format", "json"],
                shared_cache=False,
            )
            == 0
        )
        packets.append(json.loads(capsys.readouterr().out))
    assert packets[0] == packets[1] == packets[2]
    assert packets[0].get("scope") != "two_step_octal_real_digit_oracle"
