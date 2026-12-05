"""The special-prime command cannot enter research recurrence oracles."""

from __future__ import annotations

import json
from typing import Never

import pytest

import devtools.experiments.power_numbers.special_classical_ceiling as classical_ceiling
from number_compiler.api.cli import main
from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.arithmetic.polynomials import two_primary_filtration


def _forbidden(*args: object, **kwargs: object) -> Never:
    raise AssertionError("slow path entered default CLI classification")


@pytest.mark.parametrize(("family", "parameter"), [("fermat", 3), ("mersenne", 7)])
def test_classify_admitted_clock_avoids_recurrence_and_full_filtration(
    family: str,
    parameter: int,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(classical_ceiling, "fermat_classical_ceiling", _forbidden)
    monkeypatch.setattr(classical_ceiling, "mersenne_classical_ceiling", _forbidden)
    monkeypatch.setattr(
        two_primary_filtration, "pure_two_primary_image_filtration", _forbidden
    )
    assert (
        main(
            [
                family,
                "--nth",
                str(parameter),
                "--no-value",
                "--info",
                "number-theory.primality",
                "--format",
                "json",
            ]
        )
        == 0
    )
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert row["status"] == "prime" and row["decided"]
    assert "classical_ceiling_allowed" not in row
    assert "specialization_raw_squarings" not in row["certificate"]
    assert "construction_raw_squarings" not in row["certificate"]
    assert "certificate_squaring_scope" not in row["certificate"]
    assert row["certificate"]["certificate_report_version"] == 3
    assert row["certificate"]["carrier_enumeration"] == "not-performed"
    assert "carrier_states_enumerated" not in row["certificate"]
    assert "construction_states" not in row["certificate"]


@pytest.mark.parametrize(("family", "parameter"), [("fermat", 4), ("mersenne", 13)])
def test_classify_special_without_classical_fallback(
    family: str,
    parameter: int,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(classical_ceiling, "fermat_classical_ceiling", _forbidden)
    monkeypatch.setattr(classical_ceiling, "mersenne_classical_ceiling", _forbidden)
    status = main(
        [
            family,
            "--nth",
            str(parameter),
            "--no-value",
            "--info",
            "number-theory.primality",
            "--format",
            "json",
        ]
    )
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    if row["certificate"] is not None:
        if family == "fermat":
            assert row["certificate"]["construction_raw_squarings"] == 0
            assert row["certificate"]["specialization_raw_squarings"] == 0
        else:
            assert "specialization_raw_squarings" not in row["certificate"]
    if family == "fermat" or row["decided"]:
        assert status == 0 and row["status"] == "prime"
    else:
        assert status == 3 and row["status"] == "unknown"


@pytest.mark.parametrize(
    "option", ["--allow-classical-ceiling", "--max-classical-squarings"]
)
def test_removed_classical_cli_options_are_rejected(
    option: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        CanonicalSequenceCompiler, "resolve_special_theorem", _forbidden
    )
    args = [
        "fermat",
        "--nth",
        "4",
        "--no-value",
        "--info",
        "number-theory.primality",
        option,
    ]
    if option == "--max-classical-squarings":
        args.append("100")
    with pytest.raises(SystemExit) as exc:
        main(args)
    assert exc.value.code == 2


def test_composite_exponent_and_small_forms_remain_decidable(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for family, parameter, status in [
        ("mersenne", "12", "composite"),
        ("mersenne", "2", "prime"),
        ("fermat", "0", "prime"),
    ]:
        assert (
            main(
                [
                    family,
                    "--nth",
                    parameter,
                    "--no-value",
                    "--info",
                    "number-theory.primality",
                    "--format",
                    "json",
                ]
            )
            == 0
        )
        row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
        assert row["status"] == status


def test_candidate_budget_and_domain_rejected_before_theorem_work(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        CanonicalSequenceCompiler, "resolve_special_theorem", _forbidden
    )
    for args in [
        ["fermat", "20", "--max-candidate-bits", "1024"],
        ["mersenne", "1"],
        ["fermat", "-1"],
    ]:
        assert (
            main(
                [
                    args[0],
                    "--nth",
                    args[1],
                    "--no-value",
                    "--info",
                    "number-theory.primality",
                    *args[2:],
                ]
            )
            == 2
        )
        assert capsys.readouterr().err.startswith("number-compiler:")


def test_factor_output_and_extra_work_are_explicit(
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import factored_quotient

    def unavailable(*args: object, **kwargs: object) -> None:
        return None

    monkeypatch.setattr(factored_quotient, "mersenne_factored_quotient", unavailable)
    assert (
        main(
            [
                "mersenne",
                "--nth",
                "83",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ]
        )
        == 0
    )
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert row["factor_witness"] == 167
    assert row["theorem_report_version"] == 3
    assert row["etale_ring_multiplications"] == 165
    assert row["etale_ring_multiplications_scope"] == "factor_probe_issuance"
    assert "specialization_raw_squarings" not in row["certificate"]
    assert (
        main(
            [
                "mersenne",
                "--nth",
                "11",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    assert info["number-theory.primality"]["status"] == "composite"
    assert info["number-theory.factor"]["factor_witness"] == 23
    assert (
        main(
            [
                "mersenne",
                "--nth",
                "12",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    assert info["number-theory.primality"]["status"] == "composite"
    assert info["number-theory.primality"]["certificate"] is None
    assert "certificate_work_scope" not in info["number-theory.primality"]
    assert info["number-theory.factor"]["factor_expression"] == "2^2-1"


def test_no_factor_request_does_not_run_factor_probe(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.sequences.power_numbers import etale_factor

    monkeypatch.setattr(etale_factor, "_quadratic_power_pair", _forbidden)
    exit_status = main(
        [
            "mersenne",
            "--nth",
            "131",
            "--no-value",
            "--info",
            "number-theory.primality",
            "--format",
            "json",
        ]
    )
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert exit_status == (0 if row["decided"] else 3)
    assert row["theorem_report_version"] == 3
    assert "etale_ring_multiplications" not in row
    assert "etale_ring_multiplications_scope" not in row


def test_factor_prime_control_does_not_become_a_prime_certificate(
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import replace

    from number_compiler.sequences.power_numbers import mersenne_progression

    monkeypatch.setattr(
        mersenne_progression,
        "M13_PROGRESSION",
        replace(mersenne_progression.M13_PROGRESSION, residues=()),
    )
    assert (
        main(
            [
                "mersenne",
                "--nth",
                "13",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ]
        )
        == 3
    )
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert row["status"] == "unknown" and row["factor_witness"] is None
    assert row["etale_ring_multiplications"] > 0
