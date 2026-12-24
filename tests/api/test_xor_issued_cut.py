"""An exact source can issue a labelled finite octal cutoff, never a real claim."""

import json
from fractions import Fraction

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8.issued_cut import reflected_cut_index


@pytest.mark.parametrize(("factor", "first", "second"), ((2, 6, 10), (3, 4, 8)))
def test_integer_cut_restriction_and_width(
    factor: int, first: int, second: int
) -> None:
    result = NumberCompiler(shared_cache=False).issue_xor_source_cut(2, 0, factor)
    assert (result.source_integer, result.first_integer, result.second_integer) == (
        2,
        first,
        second,
    )
    assert result.widths == (1, 1, 2)
    assert result.reflected_integers == (2, first)
    assert result.products == (factor * 2, factor * first)
    assert result.finite_scaled_value == second
    assert [reflected_cut_index(i, 4) for i in range(4)] == [3, 2, 1, 0]


def test_rational_ambiguous_sides_and_cut_phase() -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(ValueError, match="ambiguous"):
        compiler.issue_xor_source_cut(Fraction(2, 3), 2, 3)
    for places in range(2, 9):
        result = compiler.issue_xor_source_cut(
            Fraction(2, 3), places, 3, allow_ambiguous=True
        )
        scale = 8**places
        source = 2 * scale // 3
        expected = scale + source + 1 if places % 2 == 0 else 6 * scale + source + 4
        assert result.source_integer == source
        assert result.second_integer == expected
        assert result.finite_scaled_value == Fraction(expected, scale)
        assert result.alternate_carry is not None


@pytest.mark.parametrize(("degree", "cut"), ((2, 90), (3, 80)))
def test_exact_root_source_bracket(degree: int, cut: int) -> None:
    result = NumberCompiler(shared_cache=False).issue_xor_source_cut(
        RootSeed(degree, Fraction(2)), 2, 2
    )
    assert result.source_kind == "irrational_root"
    assert result.source_integer == cut


def test_unsupported_anchors_invalid_domains_and_budgets() -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(ValueError, match="leading-zero"):
        compiler.issue_xor_source_cut(Fraction(1, 64), 2, 2)
    with pytest.raises((TypeError, ValueError)):
        compiler.issue_xor_source_cut(0.5, 2, 2)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="exact integer"):
        compiler.issue_xor_source_cut(True, 2, 2)
    with pytest.raises(BudgetExhausted):
        compiler.issue_xor_source_cut(Fraction(2, 3), 2, 3, max_steps=1)
    with pytest.raises(BudgetExhausted):
        compiler.issue_xor_source_cut(Fraction(2, 3), 2, 3, max_state_bits=2)
    with pytest.raises(BudgetExhausted):
        compiler.issue_xor_source_cut(RootSeed(3, Fraction(2)), 2, 2, max_work=1)


def test_cli_labels_finite_cut_and_refuses_unadmitted_sides(
    capsys: pytest.CaptureFixture[str],
) -> None:
    common = [
        "xor3rev8",
        "--seed",
        "2/3",
        "--nth",
        "2",
        "--xor-cut-places",
        "2",
        "--format",
        "json",
    ]
    assert main(common, shared_cache=False) == 2
    assert main([*common, "--xor-allow-ambiguous"], shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["scope"] == "source_authenticated_finite_cut_only"
    assert packet["reflected_infinite_sheet_authenticated"] is False
    assert int(packet["second_integer"]) == 107
    assert (
        main(
            [
                "xor2rev8",
                "--seed",
                "sqrt(2)",
                "--nth",
                "2",
                "--xor-cut-places",
                "2",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["source_kind"] == "irrational_root"


@pytest.mark.parametrize("family,seed", (("xor2rev8", "1/7"), ("xor3rev8", "sqrt(2)")))
def test_cli_noninteger_uses_checked_real_oracle(
    family: str, seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [family, "--seed", seed, "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["scope"] == "two_step_octal_real_digit_oracle"
    assert packet["high_support_certified"] is True
    assert len(packet["fractional_octal"]) == 24


@pytest.mark.parametrize("option", ("--xor-max-cut-work", "--xor-tail-limit"))
def test_cli_rejects_source_limits_without_source_observation(option: str) -> None:
    assert (
        main(["xor2rev8", "--seed", "2", "--nth", "2", option, "8"], shared_cache=False)
        == 2
    )


def test_scoped_xor_source_dispatch_rejects_foreign_family() -> None:
    from number_compiler.api.xor_issued_cut_cli import xor_source_multiplier
    from number_compiler.arithmetic.contracts.family_identity import FamilyId

    assert xor_source_multiplier(FamilyId.XOR2REV8) == 2
    assert xor_source_multiplier(FamilyId.XOR3REV8) == 3
    with pytest.raises(ValueError, match="octal XOR family"):
        xor_source_multiplier(FamilyId.DOUBLE_REVERSE)
