"""Bounded source factors reach the ordinary Fermat theorem consumer."""

import json
from builtins import pow as modular_pow
from dataclasses import replace
from typing import Never

import pytest

from number_compiler.api.cli import main
from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.projection.output_quotient import SpecialSourceGuard
from number_compiler.sequences.power_numbers import certificate
from number_compiler.sequences.power_numbers.theorem_query import with_etale_factor
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize(
    ("index", "factor"), [(9, 2424833), (11, 319489), (12, 114689)]
)
def test_bounded_factor_reaches_primality_and_factor_demands(
    index: int,
    factor: int,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("checked source factor entered the wide threshold")

    monkeypatch.setattr(certificate, "terminal_threshold_probe", forbidden)
    assert (
        main(
            [
                "fermat",
                "--nth",
                str(index),
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--max-factor-products",
                "1",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    source = (1 << (1 << index)) + 1
    assert 1 < factor < source and source % factor == 0
    assert info["number-theory.primality"]["status"] == "composite"
    assert info["number-theory.factor"]["factor_witness"] == factor
    assert (
        info["number-theory.factor"]["factor_proof"]
        == certificate.FERMAT_SHAPED_FACTOR_METHOD
    )
    assert "etale_ring_multiplications" not in info["number-theory.factor"]


@pytest.mark.parametrize("index", [7, 8, 10, 13, 14])
def test_shape_miss_preserves_exact_nonfactor_fallback(index: int) -> None:
    bounded = private_test_attribute(certificate, "_bounded_fermat_factor")
    assert callable(bounded)
    assert bounded(index) is None
    fallback = certificate.fermat_depth_certificate(index)
    result = certificate.fermat_depth_certificate(index, collect_gcd_packet=True)
    assert result == fallback


def test_shape_scan_respects_candidate_budget() -> None:
    with pytest.raises(ValueError, match="candidate exceeds max_candidate_bits"):
        certificate.fermat_depth_certificate(9, max_candidate_bits=512)


def test_factor_only_cli_issues_the_same_bound_source(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "fermat",
                "--nth",
                "9",
                "--no-value",
                "--info",
                "number-theory.factor",
                "--max-factor-products",
                "1",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
    assert packet["status"] == "available"
    assert packet["factor_witness"] == 2424833


@pytest.mark.parametrize(
    ("index", "expected_trials"), [(9, 168), (11, 172), (12, 28), (13, 288)]
)
def test_shape_search_uses_bounded_candidate_residues(
    index: int, expected_trials: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    trials: list[int] = []

    def observed(base: int, exponent: int, modulus: int) -> int:
        assert base == 2 and exponent == 1 << index
        assert modulus.bit_length() <= index + 16
        trials.append(modulus)
        return modular_pow(base, exponent, modulus)

    monkeypatch.setattr(certificate, "pow", observed, raising=False)
    bounded = private_test_attribute(certificate, "_bounded_fermat_factor")
    assert callable(bounded)
    bounded(index)
    assert len(trials) == expected_trials


def test_preissued_five_and_six_do_not_enter_shape_search(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_index: int) -> Never:
        raise AssertionError("preissued Fermat certificate entered shape search")

    monkeypatch.setattr(certificate, "_bounded_fermat_factor", forbidden)
    five = certificate.fermat_depth_certificate(5)
    six = certificate.fermat_depth_certificate(6)
    assert (five.status, five.factor_witness) == ("composite", 641)
    assert six.status == "composite"
    assert six.method == certificate.FERMAT_SIX_JOINT_CHARACTER_METHOD


def test_primality_only_does_not_enter_factor_search(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_index: int) -> Never:
        raise AssertionError("primality-only demand entered factor search")

    monkeypatch.setattr(certificate, "_bounded_fermat_factor", forbidden)
    result = certificate.fermat_depth_certificate(9)
    assert result.parameter == 9 and result.modulus_bits == (1 << 9) + 1


@pytest.mark.parametrize("factor_first", [False, True])
def test_compiler_enriches_the_same_source_in_both_demand_orders(
    factor_first: bool,
) -> None:
    compiler = CanonicalSequenceCompiler()
    if not factor_first:
        before = compiler.resolve_special_theorem("fermat", 9)
        assert before.primality is not None
        assert before.primality.parameter == 9
    found = compiler.resolve_special_theorem(
        "fermat", 9, collect_etale_factor=True, max_factor_products=0
    )
    assert found.factor_witness == 2424833
    assert found.primality is not None and found.primality.status == "composite"
    assert found.factor_query_status == "available"
    assert found.etale_ring_multiplications is None
    assert compiler.resolve_special_theorem("fermat", 9).decided


def test_cached_factor_enrichment_rejects_foreign_source() -> None:
    compiler = CanonicalSequenceCompiler()
    source = compiler.resolve_special_theorem("fermat", 9)
    foreign = replace(
        source, source_guard=SpecialSourceGuard("fermat", 10, None, "test")
    )
    with pytest.raises(ValueError, match="foreign Fermat factor source"):
        with_etale_factor(foreign, max_products=0)


def test_bounded_factor_miss_scans_the_family_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    trials: list[int] = []

    def observed(base: int, exponent: int, modulus: int) -> int:
        trials.append(modulus)
        return modular_pow(base, exponent, modulus)

    monkeypatch.setattr(certificate, "pow", observed, raising=False)
    assert certificate.fermat_shaped_factor_certificate(10) is None
    assert len(trials) == 288
