"""Dormant rank-free query owner preserves public value and stream contracts."""

from pathlib import Path
from types import SimpleNamespace

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.sequences.comma import future_live_store, rankfree_query_owner
from number_compiler.sequences.comma.future_live_graph import parse_live_graph_payload
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from tests.sequences.comma.test_future_live_store import (
    candidate_payload,
    empty_release_registry,
    register_candidate,
)


def test_empty_registry_reports_without_opening_package(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_name: str) -> Path:
        raise AssertionError("metadata and refusal must not resolve package data")

    monkeypatch.setattr(future_live_store, "files", forbidden)
    owner = RankFreeCommaTerm(1)
    assert owner.certificate_status()["status"] == "unknown"
    with pytest.raises(UnresolvedSequenceTerm):
        owner.materialize()
    owner.close()


def test_value_digits_cache_and_revocation(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    owner = RankFreeCommaTerm(1)
    assert owner.certificate_status()["runtime_verified"] is False
    assert owner.materialize(max_bits=5) == 20
    assert owner.certificate_status()["runtime_verified"] is True
    assert owner.width() == 2
    assert [owner.digit(i) for i in range(3)] == [0, 2, 0]
    assert list(owner.iter_digits()) == [0, 2]
    assert owner.tropical() == {
        "seam_kind": "next_leading_digit_fork",
        "headroom": 10,
        "margin": 7,
    }
    with pytest.raises(ValueError, match="max-output-bits"):
        owner.materialize(max_bits=4)
    monkeypatch.setattr(
        future_live_store,
        "_REGISTERED_V4_RELEASES",
        empty_release_registry(),
    )
    with pytest.raises(PermissionError, match="registration changed"):
        owner.materialize()
    owner.close()
    assert owner.ledger.nodes == 0
    assert owner.ledger.entries == 0


def test_stream_lifetime_and_generation_are_revoked(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    cache = SimpleNamespace(generation=1)
    monkeypatch.setattr(rankfree_query_owner, "get_process_cache", lambda: cache)
    owner = RankFreeCommaTerm(1)
    stream = owner.iter_digits()
    assert next(stream) == 0
    with pytest.raises(RuntimeError, match="digit stream"):
        owner.close()
    cache.generation += 1
    with pytest.raises(ValueError, match="stale comma stream"):
        next(stream)
    owner.close()
    assert owner.ledger.nodes == 0


def test_input_and_work_budget_guards(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    for index in (0, -1):
        with pytest.raises(ValueError):
            RankFreeCommaTerm(index)
    with pytest.raises(TypeError):
        RankFreeCommaTerm(True)
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    owner = RankFreeCommaTerm(1, max_work=1)
    with pytest.raises(ValueError, match="max-comma-work"):
        owner.materialize()
    owner.close()
    assert owner.ledger.nodes == 0


def test_certificate_budget_failure_rolls_back_loaded_lease(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    payload = candidate_payload()
    register_candidate(monkeypatch, tmp_path, payload)
    charges: list[int] = []
    parse_live_graph_payload(payload, charge_work=charges.append)
    owner = RankFreeCommaTerm(1, max_work=sum(charges))
    with pytest.raises(BlockContextBudgetExceeded, match="certificate work budget"):
        owner.require_certified_public_prefix()
    assert owner.certificate_status()["runtime_verified"] is False
    assert owner.ledger.nodes == 0
    assert owner.ledger.entries == 0
    owner.close()


def test_clock_counts_only_requested_weighted_prefix(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    for index, value, transitions, seams in (
        (1, 20, 0, 0),
        (2, 22, 1, 1),
        (4, 107, 3, 3),
    ):
        owner = RankFreeCommaTerm(index)
        assert owner.materialize() == value
        clock = owner.clock()
        assert clock["represented_transitions"] == transitions
        assert clock["seam_steps"] == seams
        assert clock["phase_cycles"] == 0
        assert clock["phase_prefix_transitions"] == 0
        assert clock["writer_source"] == 20
        assert clock["writer_first_stop"] == 19_999_999_918
        assert clock["writer_stop_steps"] == 412_987_858
        assert clock["writer_cut_steps"] == transitions
        assert clock["writer_elapsed_decades"] == 5
        assert clock["writer_stop_exponent"] == 10
        assert clock["writer_fork_digit"] == 2
        assert owner.clock() == clock
        owner.close()


def test_clock_includes_only_selected_first_fork_edge(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    terminal = RankFreeCommaTerm(412_987_859)
    child = RankFreeCommaTerm(412_987_860)
    terminal_clock = terminal.clock()
    child_clock = child.clock()
    assert (
        child_clock["represented_transitions"]
        == terminal_clock["represented_transitions"] + 1
    )
    assert child_clock["seam_steps"] == terminal_clock["seam_steps"] + 1
    assert child_clock["phase_cycles"] == terminal_clock["phase_cycles"]
    assert (
        child_clock["phase_prefix_transitions"]
        == terminal_clock["phase_prefix_transitions"]
    )
    assert (
        terminal_clock["writer_cut_steps"]
        == terminal_clock["writer_stop_steps"]
        == 412_987_858
    )
    assert child_clock["writer_source"] == 19_999_999_999
    assert child_clock["writer_first_stop"] == 6_999_999_999_963
    assert child_clock["writer_stop_steps"] == 143_298_005_692
    assert child_clock["writer_cut_steps"] == 0
    assert child_clock["writer_elapsed_decades"] == 2
    assert child_clock["writer_stop_exponent"] == 12
    assert child_clock["writer_fork_digit"] == 7
    assert child.materialize() == 19_999_999_999
    terminal.close()
    child.close()
