"""Source-selected finite graph paths through the public CLI."""

import json
from fractions import Fraction

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.antihydra.mahler_digit_graph import select_digit_edge


def test_source_digit_edge_matches_literal_fractional_step() -> None:
    for source in range(1, 81):
        for numerator in range(150):
            tail = Fraction(numerator, 300)
            following = (3 * tail - (source & 1)) / 2
            edge = select_digit_edge(source, tail)
            assert (edge is not None) == (0 <= following < Fraction(1, 2))
            if edge is not None:
                assert edge.lower <= tail < edge.upper
                assert edge.source_residue == source % 20
                expected_source = (3 * source + (source & 1)) // 2
                assert edge.destination == 10 * (expected_source % 10) + int(
                    10 * following
                )


def test_graph_path_has_finite_authority_and_matches_safety(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = [
        "antihydra",
        "--nth",
        "2",
        "--no-value",
        "--format",
        "json",
        "--info",
        "temporal.macro",
        "--temporal-macro-kind",
        "graph-path",
        "--temporal-macro-copies",
        "1",
        "--fractional-tail",
        "53/108",
        "--info",
        "safety.ledger",
        "--safety-ledger-detail",
        "finite-safety",
        "--safety-horizon",
        "2",
    ]
    assert main(args) == 0
    packet = json.loads(capsys.readouterr().out)
    view = packet["info"]["temporal.macro"]["views"]["graph-path"]
    assert view["law"] == "pointed-mahler-finite-path"
    assert view["authority_scope"] == "finite-source-guarded-path"
    path = view["value"]
    safety = packet["info"]["safety.ledger"]["views"]["finite-safety"]["value"]
    assert path["source"] == 17
    assert path["entry_edge"] == {
        "source_residue_mod20": 17,
        "origin": [74, 1],
        "destination": 62,
        "carry15": 7,
        "guard": ["7/15", "1/2"],
    }
    assert path["closed_row"] is False
    assert path["physical_continuation_authorized"] is False
    for key in (
        "disposition",
        "completed_ticks",
        "first_unsafe_tick",
        "integer_endpoint",
        "fractional_endpoint",
    ):
        assert path[key] == safety[key]
    assert (path["integer_endpoint"], path["fractional_endpoint"]) == (39, "17/48")


def test_admitted_graph_path_does_not_open_finite_fallback(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.antihydra import mahler_finite_safety

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("admitted graph action reopened finite safety")

    monkeypatch.setattr(mahler_finite_safety, "finite_safety", forbidden)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.macro",
                "--temporal-macro-kind",
                "graph-path",
                "--temporal-macro-copies",
                "1",
                "--fractional-tail",
                "53/108",
            ]
        )
        == 0
    )
    path = json.loads(capsys.readouterr().out)["info"]["temporal.macro"]["views"][
        "graph-path"
    ]["value"]
    assert (path["integer_endpoint"], path["fractional_endpoint"]) == (39, "17/48")


@pytest.mark.parametrize(("tail", "failure"), (("1/2", 0), ("1/10", 1)))
def test_graph_path_reports_exact_first_refusal(
    tail: str, failure: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.macro",
                "--temporal-macro-kind",
                "graph-path",
                "--temporal-macro-copies",
                "1",
                "--fractional-tail",
                tail,
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    path = packet["info"]["temporal.macro"]["views"]["graph-path"]["value"]
    assert path["disposition"] == "unsafe"
    assert path["first_unsafe_tick"] == failure
    assert path["entry_edge"] is None


def test_longer_graph_path_uses_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.sequences.antihydra import mahler_finite_safety
    from number_compiler.sequences.antihydra.runtime import ArithmeticResult

    original = mahler_finite_safety.finite_safety
    horizons: list[int] = []

    def counted(
        result: ArithmeticResult, tail: Fraction, horizon: int
    ) -> mahler_finite_safety.FiniteSafetyPacket:
        horizons.append(horizon)
        return original(result, tail, horizon)

    monkeypatch.setattr(mahler_finite_safety, "finite_safety", counted)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.macro",
                "--temporal-macro-kind",
                "graph-path",
                "--temporal-macro-copies",
                "2",
                "--fractional-tail",
                "53/108",
            ]
        )
        == 0
    )
    path = json.loads(capsys.readouterr().out)["info"]["temporal.macro"]["views"][
        "graph-path"
    ]["value"]
    assert path["entry_edge"] is not None
    assert horizons == [4]
    assert path["requested_ticks"] == 4


def test_graph_scratch_refusal_uses_finite_owner(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.hashlife.execution.dyadic_return_runs import (
        RunArithmeticWorkspace,
    )

    original = RunArithmeticWorkspace.require_bits
    refused = False

    def refuse_once(workspace: RunArithmeticWorkspace, bits: int) -> None:
        nonlocal refused
        if workspace.prefix == "mahler_finite_safety" and not refused:
            refused = True
            raise BlockContextBudgetExceeded("optional graph preparation refused")
        original(workspace, bits)

    monkeypatch.setattr(RunArithmeticWorkspace, "require_bits", refuse_once)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.macro",
                "--temporal-macro-kind",
                "graph-path",
                "--temporal-macro-copies",
                "1",
                "--fractional-tail",
                "53/108",
            ]
        )
        == 0
    )
    path = json.loads(capsys.readouterr().out)["info"]["temporal.macro"]["views"][
        "graph-path"
    ]["value"]
    assert refused
    assert (path["integer_endpoint"], path["fractional_endpoint"]) == (39, "17/48")
