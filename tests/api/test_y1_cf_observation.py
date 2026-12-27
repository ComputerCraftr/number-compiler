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
    ):
        assert "--continued-fraction-" + flag in help_text
    assert "--cf-" not in help_text


def test_guarded_output_cap_returns_json(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(_args(9) + ["--max-output-bits", "9"], shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
