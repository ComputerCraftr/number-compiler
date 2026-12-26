"""Registered forward Rule 60/90 queries keep their source and factor identities."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.api.elementary_payloads import LucasWordPayload


@pytest.mark.parametrize(
    ("family", "value", "factor"), (("rule60", "15", 0), ("rule90", "85", 1))
)
def test_registered_rule_query_and_factor(
    family: str, value: str, factor: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main([family, "--nth", "3"]) == 0
    assert capsys.readouterr().out.strip() == value
    assert (
        main(
            [
                family,
                "--nth",
                "3",
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.primality",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    evidence = result["info"]["number-theory.primality"]
    assert result["value"] is None and evidence["rule"] == family
    assert (
        evidence["classification"] == "composite" and evidence["status"] == "composite"
    )
    assert evidence["factor"] == {"family": "fermat", "index": factor}


def test_symbolic_large_query_does_not_materialize(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbidden(_self: LucasWordPayload, *, max_bits: int) -> int:
        raise AssertionError(f"unexpected materialization with cap {max_bits}")

    monkeypatch.setattr(LucasWordPayload, "materialize", forbidden)
    index = (1 << 100) | (1 << 90)
    assert (
        main(
            [
                "rule60",
                "--nth",
                str(index),
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.factor",
            ]
        )
        == 0
    )
    factor = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
    assert factor["classification"] == "composite"
    assert factor["factor"] == {"family": "fermat", "index": 90}
    assert main(["rule90", "--nth", str(index), "--format", "symbolic"]) == 0
    assert capsys.readouterr().out.strip() == f"rule90[{index}]"


def test_unknown_and_output_cap(capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        main(
            [
                "rule90",
                "--nth",
                "64",
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.primality",
            ]
        )
        == 3
    )
    info = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert info["classification"] == "unknown" and info["status"] == "unknown"
    assert main(["rule90", "--nth", "3", "--max-output-bits", "4"]) == 2
    assert "output" in capsys.readouterr().err


def test_registered_source_digits_match_both_forward_recurrences() -> None:
    from number_compiler import NumberCompiler, Rule60TermQuery, Rule90TermQuery

    compiler = NumberCompiler(shared_cache=False)
    for query_type, stride in ((Rule60TermQuery, 1), (Rule90TermQuery, 2)):
        word = 1
        for generation in range(16):
            term = compiler.project(query_type(generation))
            assert term.materialize(max_bits=100) == word
            assert tuple(
                term.digit(index) for index in range(stride * generation + 1)
            ) == tuple((word >> index) & 1 for index in range(stride * generation + 1))
            word ^= word << stride


def test_factor_status_distinguishes_known_prime_and_missing_witness(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for index, classification, status in (
        (0, "unit", "not_applicable"),
        (1, "prime", "not_applicable"),
        (64, "composite", "not_found"),
    ):
        assert (
            main(
                [
                    "rule60",
                    "--nth",
                    str(index),
                    "--no-value",
                    "--format",
                    "json",
                    "--info",
                    "number-theory.factor",
                ]
            )
            == 0
        )
        info = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
        assert info["classification"] == classification and info["status"] == status
        assert info["factor"] is None
