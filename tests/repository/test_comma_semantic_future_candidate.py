"""Bounded checks for the untrusted semantic FutureCID certificate tooling."""

from dataclasses import replace
from pathlib import Path
from typing import Literal

import pytest

from devtools.experiments.comma.comma_c1_audit import candidate_c1_return
from devtools.experiments.comma.comma_semantic_future_candidate import (
    Control,
    SemanticFutureCandidate,
    build_semantic_future_candidate,
    chart_live_graph_record,
    refine_with_witnesses,
    validate_class_rows,
    write_new,
)
from devtools.experiments.comma.comma_semantic_quotients import ordered_live_states
from number_compiler.sequences.comma.boundary_quotient import (
    BoundaryState,
    construct_completed_return,
    construct_macro,
)
from number_compiler.sequences.comma.future_codec_common import SOURCE_COUNT
from number_compiler.sequences.comma.future_live_graph import parse_live_graph_candidate
from number_compiler.sequences.comma.occurrence import (
    BoundaryOccurrence,
    OccurrencePrefixReturn,
)


def test_candidate_class_rows_reject_missing_or_unknown_ordered_slots() -> None:
    controls: tuple[Control, ...] = (("fork", 2), ("landmine", None))
    rows = ((0, 1), (None, None))
    assert validate_class_rows(controls, rows) == (controls, rows)

    for bad_controls, bad_rows in (
        (controls, ((None, 1), (None, None))),
        (controls, ((0,), (None, None))),
        ((("unknown", None),), ((None, None),)),
    ):
        with pytest.raises(ValueError):
            validate_class_rows(bad_controls, bad_rows)


def test_refinement_retains_control_and_rejects_child_order_collision() -> None:
    states = tuple(BoundaryState("N", 2, residue) for residue in range(4))
    controls: tuple[Control, ...] = (
        ("fork", 2),
        ("fork", 2),
        ("landmine", None),
        ("fork", 3),
    )
    rows = ((2, 3), (3, 2), (None, None), (0, 1))

    class_ids, collisions, _ = refine_with_witnesses(rows, controls, states)

    assert class_ids[0] != class_ids[1]
    witness = next(item for item in collisions if item.round_index == 0)
    assert witness.left_state in (states[0], states[1])
    assert witness.right_state in (states[0], states[1])
    assert witness.left_mapped_children != witness.right_mapped_children


def test_future_terminal_keeps_width_beyond_b1_code_range() -> None:
    result = construct_completed_return(BoundaryState("Z", 3, 41))

    assert result.outcome == "fork"
    assert result.destination_a == 5
    assert result.exponent_delta == 27
    assert result.endpoint.evaluate(41) == 5 * 10**68 - 55
    assert result.ordered_children == (
        BoundaryState("N", 5, 68),
        BoundaryState("Z", 5, 68),
    )
    # B1's bounded terminal encoding is not the Future event authority.
    assert 9 * result.exponent_delta + result.destination_a - 2 == 246


def test_candidate_artifact_write_preserves_existing_evidence(tmp_path: Path) -> None:
    artifact = tmp_path / "candidate.json"
    write_new(artifact, "original")
    with pytest.raises(FileExistsError):
        write_new(artifact, "replacement")
    assert artifact.read_text(encoding="utf-8") == "original"


@pytest.mark.validation
@pytest.mark.parametrize("kind", ["N", "Z"])
@pytest.mark.parametrize("a", [2, 5, 9])
@pytest.mark.parametrize("residue", [1, 5, 13, 923])
def test_candidate_c1_projection_matches_independent_fragment_accumulation(
    kind: Literal["N", "Z"], a: int, residue: int
) -> None:
    state = BoundaryState(kind, a, residue)
    exponent = residue if residue >= 5 else residue + 924
    macro = construct_macro(state, grouped_near=True)
    reference = OccurrencePrefixReturn(BoundaryOccurrence(state, exponent), macro)
    assert candidate_c1_return(state, macro, 10**exponent) == (
        reference.c1_count,
        reference.terminal_low_suffix,
    )
    foreign = BoundaryState(state.kind, 3 if a != 3 else 4, residue)
    with pytest.raises(ValueError, match="another source"):
        candidate_c1_return(foreign, macro, 10**exponent)
    unsealed = replace(macro)
    with pytest.raises(ValueError, match="component seal"):
        candidate_c1_return(state, unsealed, 10**exponent)
    with pytest.raises(ValueError, match="decimal domain"):
        candidate_c1_return(state, macro, 1)


@pytest.fixture(scope="module")
def independently_rebuilt_candidate() -> SemanticFutureCandidate:
    """One immutable source-derived graph, not a bundled candidate or runtime cache."""
    return build_semantic_future_candidate()


@pytest.mark.validation
@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
def test_candidate_source_rebuild_has_the_complete_universe(
    independently_rebuilt_candidate: SemanticFutureCandidate,
) -> None:
    assert len(independently_rebuilt_candidate.states) == SOURCE_COUNT
    assert len(independently_rebuilt_candidate.class_ids) == SOURCE_COUNT
    assert len(independently_rebuilt_candidate.occurrence_payloads) == SOURCE_COUNT


@pytest.mark.validation
@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
def test_full_chart_graph_matches_independent_source_rebuild(
    independently_rebuilt_candidate: SemanticFutureCandidate,
) -> None:
    """Compare every source and ordered edge without assuming matching CID numbers."""
    candidate = independently_rebuilt_candidate
    proposal = chart_live_graph_record()
    parsed = parse_live_graph_candidate(proposal, charge_work=lambda _amount: None)
    actual_ids = tuple(
        parsed.source_classes.lookup(state) for state in candidate.states
    )
    forward: dict[int, int] = {}
    reverse: dict[int, int] = {}
    for expected, actual in zip(candidate.class_ids, actual_ids, strict=True):
        assert forward.setdefault(expected, actual) == actual
        assert reverse.setdefault(actual, expected) == expected
    assert len(forward) == len(candidate.class_controls) == len(parsed.rows)
    live = ordered_live_states(candidate.class_children, partial=True)
    assert len(live) == 314
    for expected, actual in forward.items():
        row = parsed.rows[actual]
        assert (
            row.control.kind,
            row.control.fork_coefficient,
        ) == candidate.class_controls[expected]
        assert row.ordered_children == tuple(
            None if child is None else forward[child]
            for child in candidate.class_children[expected]
        )
        assert row.live == (expected in live)
    assert (
        not {
            "refinement_rounds",
            "refinement_collision_witnesses",
            "seam_is_projected_from_cid",
            "seam_projection_collision",
        }
        & proposal.keys()
    )
