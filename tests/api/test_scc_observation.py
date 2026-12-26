"""Bounded graph observations stay separate from physical source authority."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.double_reverse import boundary_cycles
from number_compiler.sequences.double_reverse import boundary_graph_observation as owner
from number_compiler.sequences.double_reverse.boundary_cycles import (
    CANDIDATE_COMPONENTS,
)
from number_compiler.sequences.double_reverse.boundary_graph_observation import (
    EDGE_BOUND,
    STATE_BOUND,
    WORK_BOUND,
    SCCBudgetExceeded,
    boundary_graph_observation,
)


def test_scc_budgets_reject_before_graph_enumeration(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_edge: boundary_cycles.Edge) -> boundary_cycles.BoundaryRelation:
        raise AssertionError("graph was enumerated before budget admission")

    monkeypatch.setattr(owner, "boundary_steps", forbidden)
    for states, edges, work in (
        (STATE_BOUND - 1, EDGE_BOUND, WORK_BOUND),
        (STATE_BOUND, EDGE_BOUND - 1, WORK_BOUND),
        (STATE_BOUND, EDGE_BOUND, WORK_BOUND - 1),
    ):
        with pytest.raises(SCCBudgetExceeded):
            boundary_graph_observation(
                max_states=states, max_edges=edges, max_work=work
            )


def test_registered_double_reversal_candidate_and_literal_source(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "17781568",
                "--nth",
                "0",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.scc",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.scc"]
    assert len(packet["candidate"]["components"]) == 4
    for index, component in enumerate(packet["candidate"]["components"]):
        assert component["identifier"] == index
        assert {tuple(edge) for edge in component["states"]} == CANDIDATE_COMPONENTS[
            index
        ]
    assert packet["candidate"]["states"] == 9000
    assert packet["source_guard"]["status"] == "available"
    assert packet["source_guard"]["repeat_certified"] is False
    assert packet["execution_authority"] is False


def test_five_reversal_reports_finite_guard_without_scc_claim(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "5rev10",
                "--seed",
                "2580003",
                "--nth",
                "0",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.scc",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.scc"]
    assert packet["candidate"]["scope"] == "conditional projected prefix menu"
    assert packet["candidate"]["states"] == 170
    assert packet["candidate"]["initial"] == 258
    assert any(
        258 in component["states"] for component in packet["candidate"]["components"]
    )
    assert packet["source_guard"]["status"] == "available"
    assert packet["source_guard"]["repeat_certified"] is False


def test_prefix_menu_cap_refuses_before_inlet_evaluation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse import prefix_graph_observation as owner

    def forbidden(_prefix: int, _width: int, _inlet: int) -> None:
        raise AssertionError("menu ran before budget admission")

    monkeypatch.setattr(owner, "prefix_transition", forbidden)
    for states, edges, work in (
        (owner.STATE_BOUND - 1, owner.EDGE_BOUND, owner.WORK_BOUND),
        (owner.STATE_BOUND, owner.EDGE_BOUND - 1, owner.WORK_BOUND),
        (owner.STATE_BOUND, owner.EDGE_BOUND, owner.WORK_BOUND - 1),
    ):
        with pytest.raises(owner.PrefixGraphBudgetExceeded):
            owner.prefix_graph_observation(
                258, max_states=states, max_edges=edges, max_work=work
            )


def test_ordinary_queries_do_not_acquire_candidate_graphs(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.double_reverse import (
        boundary_graph_observation as two,
    )
    from number_compiler.sequences.five_reverse import prefix_graph_observation as five

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("ordinary query acquired a candidate graph")

    monkeypatch.setattr(two, "boundary_graph_observation", forbidden)
    monkeypatch.setattr(five, "prefix_graph_observation", forbidden)
    assert main(["2rev10", "--seed", "17781568", "--nth", "0"]) == 0
    assert main(["5rev10", "--seed", "2580003", "--nth", "0"]) == 0
    capsys.readouterr()
