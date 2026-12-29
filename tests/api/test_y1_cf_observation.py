from __future__ import annotations

import json
from fractions import Fraction
from math import isqrt
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.double_reverse.radix_window import root_even_band


def _args(n: int, count: int = 9) -> list[str]:
    return [
        "2rev10",
        "--seed",
        "sqrt(8)",
        "--nth",
        "2",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-source-digits",
        str(n),
        "--continued-fraction-coefficients",
        str(count),
        "--no-value",
        "--format",
        "json",
    ]


def test_source_bracket_contains_independent_root_band() -> None:
    band = root_even_band(
        Fraction(8), 2, -3, 20, max_steps=2, max_state_bits=4096, max_work=1_000_000
    )
    prefix = 0
    for digit in band:
        prefix = 10 * prefix + digit
    band_lo = Fraction(prefix, 10**16)
    band_hi = band_lo + Fraction(1, 10**16)
    n = 9
    scale = 10**n
    source = isqrt(8 * scale * scale)
    digits = source % scale
    mask = sum(
        (digit >= "5") * 10 ** (n - i - 1) for i, digit in enumerate(f"{digits:0{n}d}")
    )
    lo = Fraction(20 * source - 99 * mask, 5 * scale)
    hi = lo + Fraction(9, 5 * scale)
    assert lo <= band_lo < band_hi <= hi


def test_cli_guard_and_source_identity(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(_args(8), shared_cache=False) == 3
    first = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert len(first["coefficients"]) == 8 and not first["complete"]
    assert main(_args(9), shared_cache=False) == 0
    second = json.loads(capsys.readouterr().out)["info"][
        "arithmetic.continued-fraction"
    ]
    assert second["coefficients"][:-1] == first["coefficients"]
    assert second["coefficients"][-1] == 39 and second["complete"]
    for seed, tick in (("sqrt(2)", "2"), ("sqrt(8)", "4"), ("2", "2")):
        args = _args(9)
        args[args.index("--seed") + 1] = seed
        args[args.index("--nth") + 1] = tick
        assert main(args, shared_cache=False) != 0
        capsys.readouterr()
    with pytest.raises(SystemExit):
        main(_args(9) + ["--trace"], shared_cache=False)
    capsys.readouterr()


def test_no_source_for_zero_or_refused_demand(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch(
        "number_compiler.sequences.double_reverse.y1_continued_fraction.isqrt"
    ) as source:
        assert main(_args(9, 0), shared_cache=False) == 0
        source.assert_not_called()
        packet = json.loads(capsys.readouterr().out)["info"][
            "arithmetic.continued-fraction"
        ]
        assert packet["source_digits"] == 0 and packet["coefficients"] == []
        assert (
            main(
                _args(9) + ["--continued-fraction-max-source-digits", "8"],
                shared_cache=False,
            )
            != 0
        )
        assert (
            main(
                _args(9) + ["--continued-fraction-max-coefficients", "8"],
                shared_cache=False,
            )
            != 0
        )
        source.assert_not_called()
        capsys.readouterr()


def test_typed_request_enforces_state_budget() -> None:
    from number_compiler.api.cli_types import PresentationOptions
    from number_compiler.api.observation_types import OutputFormat
    from number_compiler.api.y1_cf_observation import Y1CFRequest
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    with pytest.raises(BudgetExhausted, match="max-state-bits"):
        Y1CFRequest(
            9,
            9,
            9,
            9,
            64,
            PresentationOptions(format=OutputFormat.JSON, max_output_bits=100),
        )


def test_help_uses_canonical_continued_fraction_flags(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with pytest.raises(SystemExit) as exc:
        main(["2rev10", "--help"], shared_cache=False)
    assert exc.value.code == 0
    help_text = capsys.readouterr().out
    for flag in (
        "source-digits",
        "coefficients",
        "max-source-digits",
        "max-coefficients",
        "physical-cut",
        "max-work",
    ):
        assert "--continued-fraction-" + flag in help_text
    assert "--cf-" not in help_text


def test_guarded_output_cap_returns_json(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(_args(9) + ["--max-output-bits", "9"], shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"


def _physical_args(seed: str, cut: int) -> list[str]:
    return [
        "2rev10",
        "--seed",
        seed,
        "--nth",
        "2",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-source-digits",
        str(cut),
        "--continued-fraction-coefficients",
        "1",
        "--continued-fraction-physical-cut",
        str(cut),
        "--continued-fraction-max-work",
        "1000000000",
        "--no-value",
        "--format",
        "json",
    ]


@pytest.mark.parametrize(
    ("seed", "cut", "coefficient", "side"),
    (("4/3", 6, 5, "below"), ("28/3", 6, 17, "above"), ("1/7", 12, 5, "below")),
)
def test_cli_physical_cut_binds_source_and_marker_side(
    seed: str,
    cut: int,
    coefficient: int,
    side: str,
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(_physical_args(seed, cut), shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    info = packet["info"]["arithmetic.continued-fraction"]
    assert packet["value"] is None
    assert info["topology"] == "finite_radix_cut_phase"
    rational = Fraction(seed)
    assert info["source"] == {
        "numerator": rational.numerator,
        "denominator": rational.denominator,
    }
    assert info["cut"] == cut
    assert info["coefficients"] == [coefficient] and info["complete"]
    assert info["source_digits"] == cut
    assert info["first_side"] == side and info["endpoint_side"] == "unresolved"
    assert info["work_used"] > 0


def test_cli_physical_cut_preflights_and_keeps_legacy_action(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as source:
        args = _physical_args("4/3", 6)
        index = args.index("--continued-fraction-max-work")
        args[index + 1] = "1"
        assert main(args, shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        source.assert_not_called()
        args = _physical_args("4/3", 6) + [
            "--continued-fraction-max-source-digits",
            "5",
        ]
        assert main(args, shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        source.assert_not_called()
        args = _physical_args("4/3", 6) + ["--max-output-bits", "4"]
        assert main(args, shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        source.assert_not_called()
        args = _physical_args("4/3", 6)
        args[args.index("--continued-fraction-source-digits") + 1] = "5"
        assert main(args, shared_cache=False) == 2
        assert capsys.readouterr().err
        source.assert_not_called()
        args = _physical_args("4/3", 6)
        args[args.index("--continued-fraction-coefficients") + 1] = "0"
        assert main(args, shared_cache=False) == 0
        info = json.loads(capsys.readouterr().out)["info"][
            "arithmetic.continued-fraction"
        ]
        assert info["source_digits"] == 0 and info["first_side"] is None
        source.assert_not_called()
    for seed in ("1/2", "2", "sqrt(1/2)"):
        assert main(_physical_args(seed, 6), shared_cache=False) == 2
        assert capsys.readouterr().err
    assert main(_physical_args("4/3", 1), shared_cache=False) == 3
    partial = json.loads(capsys.readouterr().out)["info"][
        "arithmetic.continued-fraction"
    ]
    assert partial["coefficients"] == [] and not partial["complete"]
    assert main(_physical_args("1/7", 3), shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    assert main(_physical_args("1/7", 13), shared_cache=False) == 2
    assert "first width is not stable" in capsys.readouterr().err
    args = _physical_args("4/3", 6)
    args.remove("--no-value")
    assert main(args, shared_cache=False) == 2
    assert capsys.readouterr().err
    legacy_info = _physical_args("1/7", 12)
    cut_flag = legacy_info.index("--continued-fraction-physical-cut")
    del legacy_info[cut_flag : cut_flag + 2]
    work_flag = legacy_info.index("--continued-fraction-max-work")
    del legacy_info[work_flag : work_flag + 2]
    assert main(legacy_info, shared_cache=False) == 2
    assert "sqrt(8)" in capsys.readouterr().err
    args = _physical_args("4/3", 6)
    work = args.index("--continued-fraction-max-work")
    del args[work : work + 2]
    assert main(args, shared_cache=False) == 2
    assert capsys.readouterr().err
    assert (
        main(
            ["2rev10", "--seed", "1/7", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["value"] == "37/65"


def test_physical_cf_large_source_is_preflighted_without_decimal_conversion() -> None:
    from number_compiler.api.cli_types import PresentationOptions
    from number_compiler.api.observation_types import OutputFormat
    from number_compiler.api.y1_cf_observation import RationalCutCFRequest
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    enormous = Fraction(10**5000 + 1, 3)
    with pytest.raises(BudgetExhausted, match="max-output-bits"):
        RationalCutCFRequest(
            enormous,
            1,
            1,
            1,
            1,
            1,
            20_000,
            1_000_000,
            PresentationOptions(
                format=OutputFormat.JSON, no_value=True, max_output_bits=16
            ),
        )


def test_physical_cf_flags_require_their_observation_and_are_family_scoped(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for flag in ("--continued-fraction-physical-cut", "--continued-fraction-max-work"):
        assert (
            main(
                ["2rev10", "--seed", "1/7", "--nth", "2", flag, "2"], shared_cache=False
            )
            == 2
        )
        assert capsys.readouterr().err
    with pytest.raises(SystemExit) as help_2rev6:
        main(["2rev6", "--help"], shared_cache=False)
    assert help_2rev6.value.code == 0
    assert "--continued-fraction-physical-cut" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("family", "seed", "radix", "multiplier"),
    (
        ("5rev10", "1/7", 10, 5),
        ("2rev6", "3/5", 6, 2),
        ("3rev6", "2/5", 6, 3),
        ("2rev14", "1/3", 14, 2),
    ),
)
def test_registered_multiply_physical_cf_uses_literal_cut(
    family: str,
    seed: str,
    radix: int,
    multiplier: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )

    args = _physical_args(seed, 12)
    args[0] = family
    source = Fraction(seed)
    issued = paired_rational_second_cut(
        source,
        radix,
        multiplier,
        12,
        12,
        max_period=12,
        max_state_bits=4096,
        max_work=1_000_000_000,
    )
    whole = source.numerator // source.denominator
    width = 0
    while whole:
        whole //= radix
        width += 1
    physical = source.numerator * radix**12 // source.denominator
    first = 0
    for _ in range(width + 12):
        physical, digit = divmod(physical, radix)
        first = first * radix + digit
    first *= multiplier
    second = 0
    while first:
        first, digit = divmod(first, radix)
        second = second * radix + digit
    assert issued.value == Fraction(multiplier * second, radix**12)
    assert issued.lower <= issued.value < issued.upper
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    info = packet["info"]["arithmetic.continued-fraction"]
    assert packet["family"] == family
    assert info["coefficients"] == [issued.value.numerator // issued.value.denominator]
    assert info["first_width"] == issued.first.first_width
    assert info["first_side"] == issued.first.approach
    assert info["endpoint_side"] == issued.endpoint_side
    assert info["work_used"] == issued.work_used > 0
    args[args.index("--continued-fraction-max-work") + 1] = "1"
    assert main(args, shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"


def test_other_multiply_cf_refuses_wrong_source_and_unfunded_tick_before_acquisition(
    capsys: pytest.CaptureFixture[str],
) -> None:
    from unittest.mock import patch

    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as acquire:
        for seed in ("1/2", "2", "sqrt(1/2)"):
            args = _physical_args(seed, 12)
            args[0] = "5rev10"
            assert main(args, shared_cache=False) == 2
            assert capsys.readouterr().err
        args = _physical_args("1/7", 12)
        args[0] = "5rev10"
        args[args.index("--nth") + 1] = "4"
        assert main(args, shared_cache=False) == 2
        assert capsys.readouterr().err
        acquire.assert_not_called()
