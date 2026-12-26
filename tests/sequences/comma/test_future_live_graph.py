"""Rank-free graph candidates retain ordered slots and cannot grant authority."""

from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from typing import cast

import pytest

import devtools.experiments.comma.comma_semantic_quotients as quotient_module
from devtools.experiments.comma.comma_live_graph_export import (
    read_staged_live_graph,
    stage_live_graph_bytes,
)
from devtools.experiments.comma.comma_semantic_future_candidate import (
    chart_live_graph_record,
)
from number_compiler.sequences.comma.boundary_quotient import BoundaryState
from number_compiler.sequences.comma.future_live_graph import (
    parse_live_graph_candidate,
)
from tests.sequences.comma.support.comma_future_provider_fixture import (
    candidate_record,
    work_log,
)


def _graph_record() -> dict[str, object]:
    record = candidate_record()
    return record


@pytest.mark.parametrize("partial", [False, True])
def test_rank_free_queue_handles_dead_and_live_ordered_slots(
    partial: bool,
) -> None:
    # Repeated edges, a partial fork, a dead chain and a live cycle all matter.
    rows = ((None, None), (0, 0), (0, None), (4, 0), (3, 3))
    expected = frozenset({3, 4} if partial else {2, 3, 4})
    assert quotient_module.ordered_live_states(rows, partial=partial) == expected
    with pytest.raises(ValueError, match="leaves the graph"):
        quotient_module.ordered_live_states(((True, None),), partial=partial)


def test_rank_free_graph_selects_the_exact_ordered_live_slot() -> None:
    record = _graph_record()
    charges, charge = work_log()
    graph = parse_live_graph_candidate(record, charge_work=charge)
    assert graph.source_classes.lookup(BoundaryState("N", 2, 0)) == 0
    assert graph.source_classes.lookup(BoundaryState("N", 2, 1)) == 1
    assert graph.source_classes.lookup(BoundaryState("Z", 2, 0)) == 2
    assert graph.selected_live_child(2, charge_work=charge) == (1, 2)
    assert graph.select_source(BoundaryState("Z", 2, 0), charge_work=charge) == (
        2,
        1,
        2,
    )
    assert sum(charges) > len(graph.rows)
    with pytest.raises(ValueError, match="no live"):
        graph.selected_live_child(1, charge_work=charge)
    with pytest.raises(ValueError, match="out of range"):
        graph.selected_live_child(True, charge_work=charge)

    # The immutable snapshot cannot change after the caller mutates input.
    cast(list[object], record["live_classes"])[2] = False
    assert graph.selected_live_child(2, charge_work=charge) == (1, 2)


def test_rank_free_graph_preserves_a_live_left_slot() -> None:
    record = _graph_record()
    cast(list[object], record["ordered_children"])[2] = [2, 1]
    graph = parse_live_graph_candidate(record, charge_work=lambda _amount: None)
    assert graph.selected_live_child(2, charge_work=lambda _amount: None) == (0, 2)


def test_rank_free_graph_checks_physical_children_in_both_ordered_slots() -> None:
    graph = parse_live_graph_candidate(
        _graph_record(), charge_work=lambda _amount: None
    )
    source = BoundaryState("Z", 2, 0)
    dead_child = BoundaryState("N", 2, 1)
    live_child = BoundaryState("Z", 2, 1)
    slot, target = graph.select_ordered_source_child(
        source, (dead_child, live_child), charge_work=lambda _amount: None
    )
    assert slot == 1
    assert target is live_child
    with pytest.raises(ValueError, match="ordered N/Z slots"):
        graph.select_ordered_source_child(
            source, (live_child, dead_child), charge_work=lambda _amount: None
        )
    with pytest.raises(ValueError, match="ordered class slot"):
        graph.select_ordered_source_child(
            source,
            (BoundaryState("N", 2, 0), BoundaryState("Z", 2, 0)),
            charge_work=lambda _amount: None,
        )


def test_ordered_child_selection_rejects_coefficient_and_phase_aliases() -> None:
    graph = parse_live_graph_candidate(
        _graph_record(), charge_work=lambda _amount: None
    )
    source = BoundaryState("Z", 2, 0)
    north = BoundaryState("N", 2, 1)
    # Both Z alternatives map to the expected live class, despite the
    # physical coefficient or phase differing from the North child.
    with pytest.raises(ValueError, match="coefficient"):
        graph.select_ordered_source_child(
            source, (north, BoundaryState("Z", 3, 1)), charge_work=lambda _amount: None
        )
    with pytest.raises(ValueError, match="different exponent residues"):
        graph.select_ordered_source_child(
            source, (north, BoundaryState("Z", 2, 0)), charge_work=lambda _amount: None
        )

    altered = _graph_record()
    cast(list[object], altered["controls"])[2] = ["fork", 3]
    graph = parse_live_graph_candidate(altered, charge_work=lambda _amount: None)
    with pytest.raises(ValueError, match="coefficient"):
        graph.select_ordered_source_child(
            source, (north, BoundaryState("Z", 2, 1)), charge_work=lambda _amount: None
        )


def test_ordered_child_selection_refuses_mutation_during_work_charging() -> None:
    graph = parse_live_graph_candidate(
        _graph_record(), charge_work=lambda _amount: None
    )
    source = BoundaryState("Z", 2, 0)
    dead_child = BoundaryState("N", 2, 1)
    live_child = BoundaryState("Z", 2, 1)

    def mutate(_amount: int) -> None:
        object.__setattr__(live_child, "exponent_residue", 2)

    with pytest.raises(PermissionError, match="changed during selection"):
        graph.select_ordered_source_child(
            source, (dead_child, live_child), charge_work=mutate
        )


def test_source_selection_refuses_mutation_during_work_charging() -> None:
    graph = parse_live_graph_candidate(
        _graph_record(), charge_work=lambda _amount: None
    )
    source = BoundaryState("Z", 2, 0)

    def mutate(_amount: int) -> None:
        object.__setattr__(source, "exponent_residue", 2)

    with pytest.raises(PermissionError, match="source changed"):
        graph.select_source(source, charge_work=mutate)


def test_rank_free_graph_accepts_authored_class_proposal_without_rank() -> None:
    record = chart_live_graph_record()
    assert "class_rank_candidate" not in record
    graph = parse_live_graph_candidate(record, charge_work=lambda _amount: None)
    assert len(graph.rows) == 4716
    assert sum(row.live for row in graph.rows) == 314
    for index, row in enumerate(graph.rows):
        if not row.live:
            continue
        slot, target = graph.selected_live_child(
            index, charge_work=lambda _amount: None
        )
        assert graph.rows[index].ordered_children[slot] == target
        assert graph.rows[target].live

    # The chart-derived N2/phase-10 proposal predicts this first Fork and ordering.
    # Source issuance and physical elapsed weight remain separate proof obligations.
    source = BoundaryState("N", 2, 10)
    north = BoundaryState("N", 7, 12)
    zero = BoundaryState("Z", 7, 12)
    assert graph.select_source(source, charge_work=lambda _amount: None) == (6, 0, 1653)
    slot, selected = graph.select_ordered_source_child(
        source, (north, zero), charge_work=lambda _amount: None
    )
    assert slot == 0 and selected is north
    with pytest.raises(ValueError, match="ordered N/Z slots"):
        graph.select_ordered_source_child(
            source, (zero, north), charge_work=lambda _amount: None
        )


@pytest.mark.parametrize(
    ("field", "values", "message"),
    [
        ("live_classes", [False, False, 1], "exact booleans"),
        ("live_classes", [False, False], "columns differ"),
        ("live_classes", [False, False, False], "contains a cycle"),
        ("live_classes", [False, True, True], "one live ordered slot"),
        ("ordered_children", [[None, None], [2, 0], [1, 2]], "dead future class"),
        ("ordered_children", [[None, None], [0, 0], [2, 2]], "one live ordered slot"),
        ("ordered_children", [[None, None], [0, 0], [1, True]], "leaves the class"),
        ("ordered_children", [[None, 0], [0, 0], [1, 2]], "Landmine row"),
        ("source_radices", [3, 4, 7, 10], "source radices"),
    ],
)
def test_rank_free_graph_rejects_malformed_or_false_liveness(
    field: str, values: object, message: str
) -> None:
    record = deepcopy(_graph_record())
    record[field] = values
    with pytest.raises((TypeError, ValueError), match=message):
        parse_live_graph_candidate(record, charge_work=lambda _amount: None)


def test_old_ranked_candidate_is_not_a_v4_live_graph() -> None:
    record = candidate_record()
    record["class_rank_candidate"] = [0, 1, None]
    with pytest.raises(ValueError, match="fields differ"):
        parse_live_graph_candidate(record, charge_work=lambda _amount: None)


def test_graph_parser_stops_when_work_admission_fails() -> None:
    calls: list[int] = []

    def reject(amount: int) -> None:
        calls.append(amount)
        raise RuntimeError("budget refused")

    with pytest.raises(RuntimeError, match="budget refused"):
        parse_live_graph_candidate(_graph_record(), charge_work=reject)
    assert calls

    graph = parse_live_graph_candidate(
        _graph_record(), charge_work=lambda _amount: None
    )
    with pytest.raises(RuntimeError, match="budget refused"):
        graph.select_source(BoundaryState("Z", 2, 0), charge_work=reject)


def test_staged_graph_export_roundtrip_is_deterministic_and_untrusted() -> None:
    record = _graph_record()
    _, charge = work_log()
    payload = stage_live_graph_bytes(record, charge_work=charge)
    reordered = dict(reversed(tuple(record.items())))
    assert stage_live_graph_bytes(reordered, charge_work=charge) == payload
    graph = read_staged_live_graph(payload, charge_work=charge)
    parser_charges, parser_charge = work_log()
    encoder_charges, encoder_charge = work_log()
    parse_live_graph_candidate(record, charge_work=parser_charge)
    stage_live_graph_bytes(record, charge_work=encoder_charge)
    assert encoder_charges == parser_charges
    assert graph.artifact_sha256 == sha256(payload).hexdigest()
    assert graph.selected_live_child(2, charge_work=charge) == (1, 2)


def test_staged_graph_export_rejects_malformed_or_ambiguous_input() -> None:
    _, charge = work_log()
    record = _graph_record()
    record["live_classes"] = [False, False, False]
    with pytest.raises(ValueError, match="contains a cycle"):
        stage_live_graph_bytes(record, charge_work=charge)
    payload = stage_live_graph_bytes(_graph_record(), charge_work=charge)
    with pytest.raises(ValueError, match="not canonical"):
        read_staged_live_graph(payload.rstrip(), charge_work=charge)
    with pytest.raises(ValueError, match="duplicate"):
        read_staged_live_graph(b'{"format":1,"format":2}\n', charge_work=charge)
    with pytest.raises(ValueError, match="bounded input size"):
        read_staged_live_graph(b" " * (2 * 1024 * 1024 + 1), charge_work=charge)


def test_candidate_cli_stages_v4_and_preserves_existing_output(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import sys

    from devtools.experiments.comma import comma_semantic_future_candidate_cli as cli

    target = tmp_path / "graph.json"
    monkeypatch.setattr(cli, "chart_live_graph_record", candidate_record)
    monkeypatch.setattr(sys, "argv", ["candidate", "--output", str(target)])
    cli.main()
    payload = target.read_bytes()
    graph = read_staged_live_graph(payload, charge_work=lambda _amount: None)
    assert [row.live for row in graph.rows] == [False, False, True]
    with pytest.raises(FileExistsError):
        cli.main()
    assert target.read_bytes() == payload
