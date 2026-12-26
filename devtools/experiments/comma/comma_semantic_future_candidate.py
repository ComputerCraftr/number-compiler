"""Generate a source-derived candidate certificate for semantic FutureCID.

This is an audit/certificate producer, not a branch classifier.  It builds
the finite boundary graph from the shared chart arithmetic, retains exact
terminal control and ordered N/Z slots, and computes a stable Moore map.  The
Isabelle instance must check the emitted map against its semantic provider;
none of the Python output is proof authority.

Occurrence quantities (phase, exponent advance, affine weight, terminal
endpoint, C1 counts and widths) are returned alongside the map and never used
as CID identity.  C1 low-phase/borrow observations are reported separately so
the checked theory can either prove them as projections or preserve the
occurrence data needed to reconstruct them.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, cast

import devtools.experiments.comma.comma_semantic_future_artifact as future_artifact
from devtools.experiments.comma.comma_c1_audit import (
    C1OccurrencePayload,
    C1SeamObservation,
    CompletedMacroReturnAudit,
    c1_payloads,
)
from devtools.experiments.comma.comma_semantic_quotients import (
    build_future_graph,
    ordered_live_states,
)
from number_compiler.arithmetic.functions.finite_observer import (
    canonical_partition,
    class_members,
    map_partition_row,
    minimize_finite_observer,
    partition_equivalent,
    partition_quotient_rows,
)
from number_compiler.sequences.comma.boundary_chart import PERIOD
from number_compiler.sequences.comma.boundary_quotient import (
    BoundaryState,
    CompletedMacroReturn,
    construct_completed_return,
)
from number_compiler.sequences.comma.boundary_return import (
    validate_completed_macro_return,
)

Control = tuple[Literal["fork", "landmine"], int | None]
RawRow = tuple[int | None, int | None]
ClassRow = tuple[int | None, int | None]


@dataclass(frozen=True, slots=True)
class FutureRefinementCollision:
    """A pair rejected from one provisional CID by ordered child behavior."""

    round_index: int
    provisional_class: int
    left_state: BoundaryState
    right_state: BoundaryState
    left_mapped_children: ClassRow
    right_mapped_children: ClassRow


@dataclass(frozen=True, slots=True)
class SeamProjectionCollision:
    """Counterexample to deriving the sampled C1 seam from a candidate CID."""

    cid: int
    left_state: BoundaryState
    right_state: BoundaryState
    left_seam: C1SeamObservation | None
    right_seam: C1SeamObservation | None


@dataclass(frozen=True, slots=True)
class SemanticFutureCandidate:
    states: tuple[BoundaryState, ...]
    controls: tuple[Control, ...]
    class_ids: tuple[int, ...]
    class_controls: tuple[Control, ...]
    class_children: tuple[ClassRow, ...]
    occurrence_payloads: tuple[C1OccurrencePayload, ...]
    refinement_collisions: tuple[FutureRefinementCollision, ...]
    seam_projection_collision: SeamProjectionCollision | None
    refinement_rounds: int

    @property
    def seam_is_projected_from_cid(self) -> bool:
        return self.seam_projection_collision is None


def _as_class_row(row: tuple[int | None, ...]) -> ClassRow:
    if len(row) != 2:
        raise AssertionError("candidate transition row changed its ordered arity")
    return row[0], row[1]


def validate_class_rows(
    controls: tuple[object, ...], children: tuple[object, ...]
) -> tuple[tuple[Control, ...], tuple[ClassRow, ...]]:
    if not controls or len(controls) != len(children):
        raise ValueError("candidate class controls and edges have different shapes")
    class_count = len(controls)
    normalized_controls: list[Control] = []
    normalized_children: list[ClassRow] = []
    for control_value, row_value in zip(controls, children, strict=True):
        if not isinstance(control_value, (tuple, list)):
            raise ValueError("candidate control is malformed")
        control: Sequence[object] = cast(Sequence[object], control_value)
        if len(control) != 2:
            raise ValueError("candidate control is malformed")
        kind_value, coefficient_value = control
        if kind_value == "fork":
            if type(coefficient_value) is not int or not 2 <= coefficient_value <= 9:
                raise ValueError("candidate fork lost its exact coefficient")
            kind: Literal["fork", "landmine"] = "fork"
            coefficient: int | None = coefficient_value
        elif kind_value == "landmine" and coefficient_value is None:
            kind = "landmine"
            coefficient = None
        else:
            raise ValueError("candidate control is neither Fork a nor Landmine")
        if not isinstance(row_value, (tuple, list)):
            raise ValueError("candidate did not retain both ordered edge slots")
        row: Sequence[object] = cast(Sequence[object], row_value)
        if len(row) != 2:
            raise ValueError("candidate did not retain both ordered edge slots")
        mapped: list[int | None] = []
        for target in row:
            if target is None:
                mapped.append(None)
            elif type(target) is int and 0 <= target < class_count:
                mapped.append(target)
            else:
                raise ValueError("candidate child class leaves its quotient")
        if kind == "landmine" and mapped != [None, None]:
            raise ValueError("landmine candidate row has children")
        if kind == "fork" and any(target is None for target in mapped):
            raise ValueError("fork candidate lost an ordered child")
        normalized_controls.append((kind, coefficient))
        normalized_children.append((mapped[0], mapped[1]))
    return tuple(normalized_controls), tuple(normalized_children)


def write_new(path: Path, content: str) -> None:
    """Write new evidence or generated theory data without replacing prior work."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8", newline="\n") as target:
        target.write(content)


def _state_index(states: tuple[BoundaryState, ...]) -> dict[BoundaryState, int]:
    result = {state: index for index, state in enumerate(states)}
    if len(result) != len(states):
        raise AssertionError("boundary source enumeration contains duplicate states")
    return result


def _control(macro: CompletedMacroReturn) -> Control:
    if macro.outcome == "landmine":
        if macro.destination_a is not None or macro.ordered_children:
            raise AssertionError("landmine source row carries fork payload")
        return ("landmine", None)
    if macro.outcome != "fork" or macro.destination_a is None:
        raise AssertionError("boundary source row has no exact terminal control")
    if tuple(child.kind for child in macro.ordered_children) != ("N", "Z"):
        raise AssertionError("fork source row lost ordered N/Z children")
    if any(child.a != macro.destination_a for child in macro.ordered_children):
        raise AssertionError("fork control disagrees with its child constructors")
    return ("fork", macro.destination_a)


def _completed_macro_return(
    macro: CompletedMacroReturn,
) -> CompletedMacroReturnAudit:
    """Validate one sealed producer return and project its exact C1 header."""
    validate_completed_macro_return(macro)
    control = _control(macro)
    return CompletedMacroReturnAudit(
        macro.source,
        macro.exponent_delta,
        macro.weight,
        macro.endpoint,
        macro.ordered_children,
        control,
    )


def _rows(
    macros: tuple[CompletedMacroReturnAudit, ...],
    indices: dict[BoundaryState, int],
) -> tuple[RawRow, ...]:
    result: list[RawRow] = []
    for macro in macros:
        if not macro.ordered_children:
            result.append((None, None))
            continue
        if len(macro.ordered_children) != 2:
            raise AssertionError("source macro has an unexpected child arity")
        try:
            result.append(
                (
                    indices[macro.ordered_children[0]],
                    indices[macro.ordered_children[1]],
                )
            )
        except KeyError as exc:
            raise AssertionError(
                "source child left the declared boundary universe"
            ) from exc
    return tuple(result)


def refine_with_witnesses(
    rows: tuple[RawRow, ...],
    controls: tuple[Control, ...],
    states: tuple[BoundaryState, ...],
) -> tuple[tuple[int, ...], tuple[FutureRefinementCollision, ...], int]:
    """Refine exact-control blocks by mapped ordered children to a fixed point."""
    classes = canonical_partition(
        tuple(
            (control, tuple(target is not None for target in row))
            for control, row in zip(controls, rows, strict=True)
        )
    )
    witnesses: list[FutureRefinementCollision] = []
    round_index = 0
    while True:
        mapped = tuple(_as_class_row(map_partition_row(row, classes)) for row in rows)
        signatures = tuple(
            (classes[index], mapped[index]) for index in range(len(states))
        )
        refined = canonical_partition(signatures)
        old_groups = class_members(classes, max(classes, default=-1) + 1)
        for old_class, group in enumerate(old_groups):
            representative = group[0]
            for index in group[1:]:
                if mapped[representative] != mapped[index]:
                    witnesses.append(
                        FutureRefinementCollision(
                            round_index,
                            old_class,
                            states[representative],
                            states[index],
                            mapped[representative],
                            mapped[index],
                        )
                    )
                    # One auditable witness per split provisional class and
                    # refinement round is enough; remaining members are
                    # already covered by the exact signature comparison.
                    break
        round_index += 1
        if partition_equivalent(classes, refined):
            return refined, tuple(witnesses), round_index
        classes = refined


def _quotient_rows(
    rows: tuple[RawRow, ...],
    controls: tuple[Control, ...],
    class_ids: tuple[int, ...],
) -> tuple[tuple[Control, ...], tuple[ClassRow, ...]]:
    classes = max(class_ids, default=-1) + 1
    members = class_members(class_ids, classes)
    quotient_rows = partition_quotient_rows(rows, class_ids, classes)
    outputs: list[Control] = []
    child_rows: list[ClassRow] = []
    for cid, group in enumerate(members):
        representative = group[0]
        control = controls[representative]
        children = quotient_rows[cid]
        for index in group[1:]:
            if controls[index] != control:
                raise AssertionError("candidate CID merged distinct terminal controls")
        if len(children) != 2:
            raise AssertionError("candidate CID did not preserve both ordered slots")
        outputs.append(control)
        child_rows.append((children[0], children[1]))
    return tuple(outputs), tuple(child_rows)


def _chart_candidate_parts() -> tuple[
    tuple[int, ...], tuple[Control, ...], tuple[ClassRow, ...]
]:
    """Build one source-derived ordered quotient for either candidate format."""
    graph = build_future_graph()
    labels: tuple[Control, ...] = tuple(
        ("landmine", None) if north is None else ("fork", graph.states[north].a)
        for north, _ in graph.transitions
    )
    ids = minimize_finite_observer(graph.transitions, labels).class_ids
    controls, children = _quotient_rows(graph.transitions, labels, ids)
    return ids, controls, children


def _chart_candidate_base() -> tuple[
    dict[str, object], tuple[Control, ...], tuple[ClassRow, ...]
]:
    from number_compiler.sequences.comma.future_codec_common import (
        FUTURE_SOURCE_UNIVERSE,
    )
    from number_compiler.sequences.comma.future_live_graph import LIVE_GRAPH_AUTHORITY

    ids, controls, children = _chart_candidate_parts()
    return (
        {
            "authority": LIVE_GRAPH_AUTHORITY,
            "state_universe": FUTURE_SOURCE_UNIVERSE,
            **future_artifact.source_mdd_fields(ids),
            "controls": [list(control) for control in controls],
            "ordered_children": [list(row) for row in children],
        },
        controls,
        children,
    )


def chart_live_graph_record() -> dict[str, object]:
    """Build the untrusted v4 ordered proposal without computing ranks."""
    from number_compiler.sequences.comma.future_live_graph import LIVE_GRAPH_FORMAT

    record, _controls, children = _chart_candidate_base()
    live = ordered_live_states(children, partial=True)
    record["format"] = LIVE_GRAPH_FORMAT
    record["live_classes"] = [index in live for index in range(len(children))]
    return record


def _seam_collision(
    class_ids: tuple[int, ...],
    states: tuple[BoundaryState, ...],
    payloads: tuple[C1OccurrencePayload, ...],
) -> SeamProjectionCollision | None:
    representatives: dict[int, int] = {}
    for index, cid in enumerate(class_ids):
        first = representatives.setdefault(cid, index)
        if payloads[first].seam != payloads[index].seam:
            return SeamProjectionCollision(
                cid,
                states[first],
                states[index],
                payloads[first].seam,
                payloads[index].seam,
            )
    return None


def build_semantic_future_candidate() -> SemanticFutureCandidate:
    """Construct the exact-control Moore candidate without count assertions.

    The returned CID is a candidate map only.  A concrete Isabelle instance
    must check each map, control, and ordered-child equation against its
    provider before using its ordered transitions.
    """
    states = tuple(
        BoundaryState(kind, a, residue)
        for kind in ("N", "Z")
        for a in range(2, 10)
        for residue in range(PERIOD)
    )
    indices = _state_index(states)
    # The same canonical chart walk publishes only a sealed terminal header;
    # it does not build fragment arrays or indexed prefixes for this audit.
    macros = tuple(
        _completed_macro_return(construct_completed_return(state, grouped_near=True))
        for state in states
    )
    controls = tuple(macro.control for macro in macros)
    rows = _rows(macros, indices)
    payloads = c1_payloads(states, macros, indices)
    class_ids, witnesses, rounds = refine_with_witnesses(rows, controls, states)
    class_controls, class_children = _quotient_rows(rows, controls, class_ids)
    return SemanticFutureCandidate(
        states,
        controls,
        class_ids,
        class_controls,
        class_children,
        payloads,
        witnesses,
        _seam_collision(class_ids, states, payloads),
        rounds,
    )


__all__ = [
    "C1OccurrencePayload",
    "C1SeamObservation",
    "FutureRefinementCollision",
    "SeamProjectionCollision",
    "SemanticFutureCandidate",
    "build_semantic_future_candidate",
]


def main() -> None:
    """Run the semantic FutureCID candidate command line."""
    from devtools.experiments.comma.comma_semantic_future_candidate_cli import (
        main as run_cli,
    )

    run_cli()


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
