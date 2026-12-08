"""Source-first cyclotomic DAG for complete-decade comma summaries.

The quotient is indexed by the 46 canonical sector-one offsets.  Its input
clock remains the four occurrence characters ``(r mod 4, r mod 3, r mod 7,
r mod 11)``.  Entry selectors are built only from the local displacement
period, Near transitions use the exact phase-free chart law, and Cross moves
advance the external clock once.  The result carries only complete-decade
height and terminal control: it does not certify ordered writer output or
source admission, and is not a replacement for those authorities.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import product
from math import gcd, lcm
from typing import Final

from devtools.experiments.comma.decision_operations import (
    ArenaRoot,
    arena_root,
    decision_apply,
    decision_choose,
    decision_translate_coordinates,
)
from number_compiler.arithmetic.functions.decision import (
    DecisionStructureMetrics,
    MultiTerminalDecisionArena,
)
from number_compiler.sequences.comma.arithmetic import (
    cycle_power_residue,
    cycle_residue_period,
    cycle_transfer,
)
from number_compiler.sequences.comma.boundary_chart import (
    BoundaryChart,
    NearChartTarget,
    initial_chart,
    near_chart_target,
    validate_chart,
)
from number_compiler.sequences.comma.cyclotomic_clock import CyclotomicClock
from number_compiler.sequences.comma.domain import canonical_offset_orbit

_CLOCK_DOMAINS: Final = (4, 3, 7, 11)
_FULL_CLOCK_MASKS: Final = tuple((1 << domain) - 1 for domain in _CLOCK_DOMAINS)
_OFFSET_COORDINATES: Final = tuple(range(91))


@dataclass(frozen=True, slots=True)
class StopControl:
    terminal: int

    def __post_init__(self) -> None:
        if type(self.terminal) is not int or self.terminal not in (0, *range(2, 10)):
            raise ValueError("comma terminal control must be Landmine or Fork 2..9")


@dataclass(frozen=True, slots=True)
class CrossControl:
    offset: int

    def __post_init__(self) -> None:
        if type(self.offset) is not int or not 0 <= self.offset <= 90:
            raise ValueError("comma summary cross offset must be canonical")


@dataclass(frozen=True, slots=True)
class DecadeSummary:
    """Exact complete-decade height and terminal control."""

    height: int
    terminal: int

    def __post_init__(self) -> None:
        if type(self.height) is not int or self.height < 0:
            raise ValueError("comma summary height must be a nonnegative integer")
        if type(self.terminal) is not int or self.terminal not in (0, *range(2, 10)):
            raise ValueError("comma summary terminal must be Landmine or Fork 2..9")


@dataclass(frozen=True, slots=True)
class SourceFirstSummaryMetrics:
    """Root-reachable DAG size and fixed-point iteration measurements."""

    offset_representatives: int
    local_entry_characters: int
    arena_nodes: int
    control_nodes: int
    control_terminals: int
    summary_nodes: int
    summary_terminals: int
    recurrence_updates: int


@dataclass(frozen=True, slots=True)
class EntryBinding:
    """Source-issued selector and ordered local successor charts."""

    source: BoundaryChart
    control: ArenaRoot
    displacement: int
    selector: ArenaRoot
    cases: tuple[tuple[int, BoundaryChart], ...]


@dataclass(frozen=True, slots=True)
class NearBinding:
    """One Near transition and its exact physical increment."""

    source: BoundaryChart
    control: ArenaRoot
    target: NearChartTarget


@dataclass(frozen=True, slots=True)
class CrossBinding:
    """Physical crossing chart and its canonical receiving offset."""

    source: BoundaryChart
    control: ArenaRoot
    receiving_offset: int


SourceBinding = EntryBinding | NearBinding | CrossBinding


@dataclass(frozen=True, slots=True)
class SourceFirstSummaryDAG:
    """Reduced exact summary functions, with clock kept as occurrence input.

    This bounded arithmetic value is deliberately not a source certificate.
    A caller must establish its own admitted-source, phase, and consumer
    authority before using it in a release proof or production result.
    """

    _arena: MultiTerminalDecisionArena = field(repr=False, compare=False)
    offsets: tuple[int, ...]
    _roots: tuple[ArenaRoot, ...] = field(repr=False, compare=False)
    _control_roots: tuple[ArenaRoot, ...] = field(repr=False, compare=False)
    _source_bindings: tuple[SourceBinding, ...] = field(repr=False, compare=False)
    metrics: SourceFirstSummaryMetrics

    def __post_init__(self) -> None:
        if type(self.metrics) is not SourceFirstSummaryMetrics:
            raise ValueError("malformed comma source-first summary metrics")
        metric_values = (
            self.metrics.offset_representatives,
            self.metrics.local_entry_characters,
            self.metrics.arena_nodes,
            self.metrics.control_nodes,
            self.metrics.control_terminals,
            self.metrics.summary_nodes,
            self.metrics.summary_terminals,
            self.metrics.recurrence_updates,
        )
        if (
            type(self._arena) is not MultiTerminalDecisionArena
            or type(self.offsets) is not tuple
            or type(self._roots) is not tuple
            or type(self._control_roots) is not tuple
            or len(self.offsets) != len(self._roots)
            or len(self.offsets) != len(self._control_roots)
            or not self.offsets
            or tuple(sorted(set(self.offsets))) != self.offsets
            or any(
                type(offset) is not int or not 0 <= offset <= 90
                for offset in self.offsets
            )
            or self.offsets != _canonical_offsets()
            or any(
                type(root) is not ArenaRoot
                or root.arena is not self._arena
                or not 0 <= root.node < self._arena.node_count
                for root in (*self._roots, *self._control_roots)
            )
            or any(type(value) is not int or value < 0 for value in metric_values)
            or self.metrics.offset_representatives != len(self.offsets)
        ):
            raise ValueError("malformed comma source-first summary DAG")

    def source_bindings(self) -> tuple[SourceBinding, ...]:
        """Return immutable local charts and their source-bound outputs."""
        return self._source_bindings

    def roots(self) -> tuple[tuple[int, ArenaRoot, ArenaRoot], ...]:
        """Return each coordinate with its source control and summary roots."""
        return tuple(zip(self.offsets, self._control_roots, self._roots, strict=True))

    def lookup(self, coordinate: int, phase: int | CyclotomicClock) -> DecadeSummary:
        """Read one exact offset/clock summary after boundary validation."""
        if type(coordinate) is not int or not 0 <= coordinate <= 90:
            raise ValueError("comma summary coordinate must be a canonical root offset")
        if type(phase) is int:
            if not 0 <= phase < 924:
                raise ValueError("comma summary phase must lie in one 924-phase orbit")
            clock = CyclotomicClock.from_phase(phase)
        elif type(phase) is CyclotomicClock:
            clock = phase
        else:
            raise TypeError("comma summary lookup requires an exact phase or clock")
        representative = _representative_map(self.offsets)[
            canonical_offset_orbit(coordinate)
        ]
        try:
            root_index = self.offsets.index(representative)
        except ValueError as error:
            raise ValueError("comma summary offset is absent from the DAG") from error
        value = self._arena.evaluate(
            self._roots[root_index].node,
            (clock.mod4, clock.mod3, clock.mod7, clock.mod11),
        )
        if type(value) is not DecadeSummary:
            raise ValueError("comma summary DAG contains an unresolved terminal")
        return value


def _representative_map(offsets: tuple[int, ...]) -> dict[int, int]:
    return {canonical_offset_orbit(offset): offset for offset in offsets}


def _canonical_offsets() -> tuple[int, ...]:
    representatives: dict[int, int] = {}
    for coordinate in _OFFSET_COORDINATES:
        representatives.setdefault(canonical_offset_orbit(coordinate), coordinate)
    result = tuple(sorted(representatives.values()))
    if len(result) != 46:
        raise ArithmeticError("comma offset orbit no longer has 46 representatives")
    return result


def _clock_selector(arena: MultiTerminalDecisionArena, displacement: int) -> ArenaRoot:
    """Build one local Entry character without enumerating all 924 phases."""
    period = cycle_residue_period(displacement)
    axes = tuple(
        axis for axis, domain in enumerate(_CLOCK_DOMAINS) if gcd(period, domain) > 1
    )
    projected_period = lcm(*(_CLOCK_DOMAINS[axis] for axis in axes)) if axes else 1
    if projected_period % period:
        raise ArithmeticError("local Entry period is not carried by the CRT ports")

    boxes: list[tuple[object, tuple[int, ...]]] = []
    ranges = tuple(range(_CLOCK_DOMAINS[axis]) for axis in axes)
    combinations = product(*ranges) if ranges else ((),)
    for values in combinations:
        components = [0, 0, 0, 0]
        selectors = list(_FULL_CLOCK_MASKS)
        for axis, value in zip(axes, values, strict=True):
            components[axis] = value
            selectors[axis] = 1 << value
        clock = CyclotomicClock(*components)
        power = cycle_power_residue(displacement, clock)
        boxes.append((power, tuple(selectors)))
    return arena_root(arena, arena.build_labeled_boxes(boxes, default=None))


def _root_metrics(
    arena: MultiTerminalDecisionArena, roots: tuple[ArenaRoot, ...]
) -> DecisionStructureMetrics:
    pending = [root.node for root in roots]
    seen: set[int] = set()
    terminals = internal = groups = selector_bits = 0
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        seen.add(node)
        record = arena.decision_record(node)
        if record[0] == "T":
            terminals += 1
            continue
        internal += 1
        groups += len(record[2])
        selector_bits += sum(mask.bit_count() for _child, mask in record[2])
        pending.extend(arena.children_of(node))
    return DecisionStructureMetrics(terminals, internal, groups, selector_bits)


def _lift_summary(values: tuple[object, ...]) -> object:
    if len(values) != 1:
        raise ArithmeticError("comma summary lift expects one terminal value")
    value = values[0]
    if value is None:
        return None
    if type(value) is not DecadeSummary:
        raise ArithmeticError("comma summary recurrence selected an invalid value")
    return DecadeSummary(value.height + 1, value.terminal)


def build_source_first_summary_dag(
    *, include_boundary_sources: bool = False
) -> SourceFirstSummaryDAG:
    """Construct the exact 46-root summary DAG from checked chart arithmetic.

    Construction begins with local Entry characters over only the required
    CRT clock axes.  It then computes the deterministic decade recurrence to
    structural equality.  If the finite recurrence stabilizes with an
    unresolved admitted leaf, construction fails closed instead of assigning
    a guessed height or exposing a partial table.
    """
    if type(include_boundary_sources) is not bool:
        raise TypeError("comma boundary source selection must be boolean")
    arena = MultiTerminalDecisionArena(_CLOCK_DOMAINS)
    offsets = _canonical_offsets()
    representatives = _representative_map(offsets)
    entry_displacements: set[int] = set()

    prepared_entries: dict[
        BoundaryChart, tuple[ArenaRoot, tuple[tuple[int, BoundaryChart], ...]]
    ] = {}
    prepared_near: dict[BoundaryChart, NearChartTarget] = {}
    compiled: dict[BoundaryChart, ArenaRoot] = {}

    def dependencies(chart: BoundaryChart) -> tuple[BoundaryChart, ...]:
        validate_chart(0, chart)
        if chart.delta:
            return ()
        if chart.kind == "near":
            target = near_chart_target(chart)
            prepared_near[chart] = target
            return () if target.next_chart is None else (target.next_chart,)

        transfer = cycle_transfer(chart.leading, chart.coordinate % 10)
        entry_displacements.add(transfer.displacement)
        selector = _clock_selector(arena, transfer.displacement)
        extra = int(chart.leading < 9)
        cases: list[tuple[int, BoundaryChart]] = []
        for power, _box in arena.iter_labeled_boxes(
            selector.node, include_default=False
        ):
            if type(power) is not int:
                raise ArithmeticError("comma Entry selector has a nonnumeric value")
            headroom = (
                1
                + extra
                + (power - chart.coordinate - 1 - extra) % transfer.displacement
            )
            cases.append(
                (
                    power,
                    BoundaryChart("near", chart.leading, chart.delta, headroom),
                )
            )
        prepared_entries[chart] = (selector, tuple(cases))
        return tuple(dict.fromkeys(target for _power, target in cases))

    def compile_chart(root: BoundaryChart) -> ArenaRoot:
        stack: list[tuple[BoundaryChart, bool]] = [(root, False)]
        active: set[BoundaryChart] = set()
        while stack:
            chart, ready = stack.pop()
            if chart in compiled:
                continue
            if not ready:
                if chart in active:
                    raise ArithmeticError("comma local chart contains a control cycle")
                active.add(chart)
                children = dependencies(chart)
                stack.append((chart, True))
                for child in reversed(children):
                    if child in active:
                        raise ArithmeticError(
                            "comma local chart dependency revisits an active source"
                        )
                    if child not in compiled:
                        stack.append((child, False))
                continue

            if chart.delta:
                offset = representatives.get(canonical_offset_orbit(chart.coordinate))
                if offset is None:
                    raise ValueError("comma cross target has no canonical offset")
                result = arena_root(arena, arena.terminal(CrossControl(offset)))
            elif chart.kind == "near":
                target = prepared_near[chart]
                next_chart = target.next_chart
                if next_chart is None:
                    result = arena_root(
                        arena, arena.terminal(StopControl(target.fork_a or 0))
                    )
                else:
                    result = compiled[next_chart]
            else:
                selector, prepared_cases = prepared_entries[chart]
                cases: dict[object, ArenaRoot] = {
                    power: compiled[next_chart] for power, next_chart in prepared_cases
                }
                result = decision_choose(arena, selector, cases)
            compiled[chart] = result
            active.remove(chart)
        return compiled[root]

    control_roots = tuple(
        compile_chart(BoundaryChart("entry", 1, 0, offset)) for offset in offsets
    )
    control_metrics = _root_metrics(arena, control_roots)
    if include_boundary_sources:
        for kind in ("N", "Z"):
            for leading in range(2, 10):
                compile_chart(initial_chart(kind, leading))
    bindings: list[SourceBinding] = []
    ordered_sources = sorted(
        compiled,
        key=lambda chart: (chart.kind, chart.leading, chart.delta, chart.coordinate),
    )
    for chart in ordered_sources:
        control = compiled[chart]
        if chart.delta:
            receiving = representatives.get(canonical_offset_orbit(chart.coordinate))
            if receiving is None:
                raise ValueError("comma crossing has no canonical receiving offset")
            bindings.append(CrossBinding(chart, control, receiving))
        elif chart.kind == "near":
            bindings.append(NearBinding(chart, control, prepared_near[chart]))
        else:
            selector, entry_cases = prepared_entries[chart]
            unique: dict[int, BoundaryChart] = {}
            for power, successor in entry_cases:
                if power in unique and unique[power] != successor:
                    raise ArithmeticError("same Entry residue has different successors")
                unique[power] = successor
            displacement = cycle_transfer(
                chart.leading, chart.coordinate % 10
            ).displacement
            bindings.append(
                EntryBinding(
                    chart,
                    control,
                    displacement,
                    selector,
                    tuple(sorted(unique.items())),
                )
            )

    current = {offset: arena_root(arena, arena.terminal(None)) for offset in offsets}
    shift = (1, 1, 1, 1)
    recurrence_updates = 0
    while True:
        shifted = {
            offset: decision_translate_coordinates(arena, current[offset], shift)
            for offset in offsets
        }
        lifted = {
            offset: decision_apply(arena, (shifted[offset],), _lift_summary)
            for offset in offsets
        }
        next_roots: list[ArenaRoot] = []
        for control_root in control_roots:
            cases: dict[object, ArenaRoot] = {}
            for action, _box in arena.iter_labeled_boxes(
                control_root.node, include_default=False
            ):
                if type(action) is StopControl:
                    cases[action] = arena_root(
                        arena, arena.terminal(DecadeSummary(0, action.terminal))
                    )
                elif type(action) is CrossControl:
                    cases[action] = lifted[action.offset]
                else:
                    raise ArithmeticError("comma control DAG has an unknown action")
            next_roots.append(decision_choose(arena, control_root, cases))
        next_root_tuple = tuple(next_roots)
        current_roots = tuple(current[offset] for offset in offsets)
        if next_root_tuple == current_roots:
            if any(
                value is None
                for root in next_root_tuple
                for value, _box in arena.iter_labeled_boxes(root.node)
            ):
                raise ValueError(
                    "comma summary recurrence has unresolved admitted leaves"
                )
            break
        current = dict(zip(offsets, next_root_tuple, strict=True))
        recurrence_updates += 1

    summary_metrics = _root_metrics(arena, next_root_tuple)
    return SourceFirstSummaryDAG(
        arena,
        offsets,
        next_root_tuple,
        control_roots,
        tuple(bindings),
        SourceFirstSummaryMetrics(
            len(offsets),
            len(entry_displacements),
            arena.node_count,
            control_metrics.internal_nodes + control_metrics.terminals,
            control_metrics.terminals,
            summary_metrics.internal_nodes + summary_metrics.terminals,
            summary_metrics.terminals,
            recurrence_updates,
        ),
    )


__all__ = [
    "DecadeSummary",
    "SourceFirstSummaryDAG",
    "SourceFirstSummaryMetrics",
    "build_source_first_summary_dag",
]
