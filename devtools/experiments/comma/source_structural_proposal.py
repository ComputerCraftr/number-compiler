"""Untrusted ordered future classes compiled from 16 boundary source charts.

This experiment emits proposal records for a kernel checker, not proof authority.
No historical rank table or concrete-phase scan participates in construction.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, replace
from functools import lru_cache
from typing import Literal

from devtools.experiments.comma.decision_operations import (
    ArenaRoot,
    arena_root,
    compact_decision_roots,
    decision_apply,
    decision_choose,
    decision_translate_coordinates,
)
from devtools.experiments.comma.source_first_summary import (
    CrossControl,
    DecadeSummary,
    EntryBinding,
    SourceFirstSummaryDAG,
    StopControl,
    build_source_first_summary_dag,
)
from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.sequences.comma.boundary_chart import BoundaryChart, initial_chart

BoundaryKind = Literal["N", "Z"]
_BOUNDARIES: tuple[tuple[BoundaryKind, int], ...] = tuple(
    (kind, a) for kind in ("N", "Z") for a in range(2, 10)
)


@dataclass(frozen=True, slots=True)
class BoundaryReader:
    """Original chart and its projected outcome/class decision roots."""

    kind: BoundaryKind
    digit: int
    source: BoundaryChart
    outcome: ArenaRoot
    future_class: ArenaRoot


@dataclass(frozen=True, slots=True)
class OrderedClass:
    """Terminal label and physical exponent advance, then N and Z class IDs."""

    output: DecadeSummary
    children: tuple[int, ...]
    live: bool


@dataclass(frozen=True, slots=True)
class StructuralProposal:
    """Untrusted proposal; local bindings retain exact raw source recipes."""

    source: SourceFirstSummaryDAG
    readers: tuple[BoundaryReader, ...]
    classes: tuple[OrderedClass, ...]
    refinements: int


def _compact_proposal_state(
    dag: SourceFirstSummaryDAG,
    outcomes: dict[tuple[BoundaryKind, int], ArenaRoot],
    current: dict[tuple[BoundaryKind, int], ArenaRoot],
    node_limit: int,
) -> tuple[
    SourceFirstSummaryDAG,
    dict[tuple[BoundaryKind, int], ArenaRoot],
    dict[tuple[BoundaryKind, int], ArenaRoot],
]:
    bindings = dag.source_bindings()
    summary_roots = dag.roots()
    roots = [
        root for _, control, summary in summary_roots for root in (control, summary)
    ]
    roots.extend(binding.control for binding in bindings)
    roots.extend(
        binding.selector for binding in bindings if type(binding) is EntryBinding
    )
    roots.extend(outcomes[head] for head in _BOUNDARIES)
    roots.extend(current[head] for head in _BOUNDARIES)
    compacted = compact_decision_roots(roots, node_limit=node_limit)
    moved = {old.node: new for old, new in zip(roots, compacted, strict=True)}

    def remap(root: ArenaRoot) -> ArenaRoot:
        return moved[root.node]

    new_bindings = tuple(
        replace(
            binding, control=remap(binding.control), selector=remap(binding.selector)
        )
        if type(binding) is EntryBinding
        else replace(binding, control=remap(binding.control))
        for binding in bindings
    )
    new_dag = replace(
        dag,
        _arena=compacted[0].arena,
        _roots=tuple(remap(summary) for _, _, summary in summary_roots),
        _control_roots=tuple(remap(control) for _, control, _ in summary_roots),
        _source_bindings=new_bindings,
    )
    return (
        new_dag,
        {head: remap(outcomes[head]) for head in _BOUNDARIES},
        {head: remap(current[head]) for head in _BOUNDARIES},
    )


def build_source_structural_proposal(
    *, node_limit: int = 600_000
) -> StructuralProposal:
    """Build ordered classes from guarded chart actions, with bounded refusal."""
    if type(node_limit) is not int or node_limit <= 0:
        raise ValueError("comma structural proposal node limit must be positive")
    dag = build_source_first_summary_dag(include_boundary_sources=True)
    summaries = {offset: root for offset, _, root in dag.roots()}
    arena = next(iter(summaries.values())).arena
    controls = {binding.source: binding.control for binding in dag.source_bindings()}
    if arena.node_count > node_limit:
        raise ValueError("comma structural proposal exceeds its node limit")

    def leaves(root: ArenaRoot) -> set[object]:
        return {value for value, _guard in arena.iter_labeled_boxes(root.node)}

    def constant(value: object) -> ArenaRoot:
        return arena_root(arena, arena.terminal(value))

    @lru_cache(maxsize=30_000)
    def shifted(root: ArenaRoot, distance: int) -> ArenaRoot:
        return decision_translate_coordinates(arena, root, (distance,) * 4)

    def extend(values: tuple[object, ...]) -> DecadeSummary:
        value = values[0]
        if len(values) != 1 or type(value) is not DecadeSummary:
            raise ValueError("comma structural crossing has an unresolved summary")
        return DecadeSummary(value.height + 1, value.terminal)

    outcomes: dict[tuple[BoundaryKind, int], ArenaRoot] = {}
    control: ArenaRoot | None = None
    cases: dict[object, ArenaRoot] = {}
    for head in _BOUNDARIES:
        chart = initial_chart(*head)
        control = controls.get(chart)
        if control is None:
            raise ValueError("comma structural proposal is missing an initial source")
        cases.clear()
        for action in leaves(control):
            if type(action) is StopControl:
                cases[action] = constant(DecadeSummary(0, action.terminal))
            elif type(action) is CrossControl:
                cases[action] = decision_apply(
                    arena, (shifted(summaries[action.offset], 1),), extend
                )
            else:
                raise ValueError("comma initial chart has an unsupported control")
        outcomes[head] = decision_choose(arena, control, cases)
    del summaries, controls, control, cases
    labels: set[DecadeSummary] = set()
    root: ArenaRoot | None = None
    for root in outcomes.values():
        for label in leaves(root):
            if type(label) is not DecadeSummary:
                raise ValueError("comma structural output contains an unresolved label")
            labels.add(label)
    ordered = sorted(labels, key=lambda label: (label.height, label.terminal))
    ids: dict[object, int] = {label: index for index, label in enumerate(ordered)}
    current = {
        head: decision_apply(arena, (root,), lambda values: ids[values[0]])
        for head, root in outcomes.items()
    }
    del root
    previous_count = len(ids)
    refinements = 0
    while True:
        root = None
        candidates: dict[object, ArenaRoot] = {}
        north: ArenaRoot | None = None
        zero: ArenaRoot | None = None
        for label in ordered:
            if not label.terminal:
                candidates[label] = constant((label, -1, -1))
            else:
                north = shifted(current[("N", label.terminal)], label.height)
                zero = shifted(current[("Z", label.terminal)], label.height)

                def attach(
                    values: tuple[object, ...], label: DecadeSummary = label
                ) -> tuple[DecadeSummary, object, object]:
                    return label, values[0], values[1]

                candidates[label] = decision_apply(arena, (north, zero), attach)
        roots = {
            head: decision_choose(
                arena, root, {label: candidates[label] for label in leaves(root)}
            )
            for head, root in outcomes.items()
        }
        signatures: set[tuple[DecadeSummary, int, int]] = set()
        for root in roots.values():
            for item in leaves(root):
                if (
                    not is_object_tuple(item)
                    or len(item) != 3
                    or type(item[0]) is not DecadeSummary
                    or type(item[1]) is not int
                    or type(item[2]) is not int
                ):
                    raise ValueError(
                        "comma structural class has malformed ordered output"
                    )
                signatures.add((item[0], item[1], item[2]))
        alphabet = sorted(
            signatures,
            key=lambda item: (item[0].height, item[0].terminal, item[1], item[2]),
        )
        index: dict[object, int] = {label: ix for ix, label in enumerate(alphabet)}

        def class_index(
            values: tuple[object, ...], mapping: dict[object, int] = index
        ) -> int:
            return mapping[values[0]]

        next_roots = {
            head: decision_apply(arena, (root,), class_index)
            for head, root in roots.items()
        }
        parents: dict[int, int] = {}
        pairs: ArenaRoot | None = None
        for head in _BOUNDARIES:
            pairs = decision_apply(arena, (next_roots[head], current[head]), tuple)
            for pair in leaves(pairs):
                if not is_object_tuple(pair) or len(pair) != 2:
                    raise ValueError(
                        "comma structural refinement has malformed classes"
                    )
                new, old = pair
                if type(new) is not int or type(old) is not int:
                    raise ValueError(
                        "comma structural refinement has malformed classes"
                    )
                if new in parents and parents[new] != old:
                    raise ValueError("comma structural refinement merged prior classes")
                parents[new] = old
        if (
            len(parents) != len(alphabet)
            or len(set(parents.values())) != previous_count
        ):
            raise ValueError("comma structural refinement lost an admitted class")
        refinements += 1
        current = next_roots
        if arena.node_count > node_limit:
            raise ValueError("comma structural proposal exceeds its node limit")
        if len(alphabet) == previous_count:
            break
        previous_count = len(alphabet)
        shifted.cache_clear()
        del candidates, roots, next_roots, pairs, root, north, zero
        dag, outcomes, current = _compact_proposal_state(
            dag, outcomes, current, node_limit
        )
        arena = current[_BOUNDARIES[0]].arena
    renaming = {old: new for new, old in parents.items()}
    edges = [
        () if north == zero == -1 else (renaming[north], renaming[zero])
        for _, north, zero in alphabet
    ]
    reverse: list[list[int]] = [[] for _ in edges]
    remaining = [len(children) for children in edges]
    for parent, children in enumerate(edges):
        for child in children:
            reverse[child].append(parent)
    dead: set[int] = set()
    pending = deque(index for index, count in enumerate(remaining) if not count)
    while pending:
        child = pending.popleft()
        dead.add(child)
        for parent in reverse[child]:
            remaining[parent] -= 1
            if not remaining[parent]:
                pending.append(parent)
    for class_id, children in enumerate(edges):
        if sum(child not in dead for child in children) != (
            0 if class_id in dead else 1
        ):
            raise ValueError("comma structural proposal has no unique live successor")
    readers = tuple(
        BoundaryReader(
            kind,
            digit,
            initial_chart(kind, digit),
            outcomes[(kind, digit)],
            current[(kind, digit)],
        )
        for kind, digit in _BOUNDARIES
    )
    records = tuple(
        OrderedClass(label, edges[index], index not in dead)
        for index, (label, _, _) in enumerate(alphabet)
    )
    return StructuralProposal(dag, readers, records, refinements)
