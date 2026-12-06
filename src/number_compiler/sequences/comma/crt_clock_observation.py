"""Source-bound physical clock and terminal readout for the CRT locator."""

from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction
from math import gcd
from typing import TYPE_CHECKING, NamedTuple

from number_compiler.sequences.comma.arithmetic import sector_child_increments
from number_compiler.sequences.comma.crt_source_geometry import Chart, SectorArc
from number_compiler.sequences.comma.crt_weighted_clock import (
    Charge,
    CRTContraction,
    CRTSelection,
    CRTWeightedClock,
    GroupingAction,
    GuardedCycle,
    chart_order,
    locate_crt_selection,
    phase_arcs,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SourceStopObservation,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
    PERIOD,
    ClockAction,
    LiteralIndexQuery,
    RationalOrigin,
    literal_cut,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle


class CRTClockObservation(NamedTuple):
    """One published source's exact literal cut and separate writer fields."""

    value: int
    cycles: int
    prefix: int
    seams: int
    represented: int
    stop: SourceStopObservation


def _natural_fraction(value: Fraction, label: str) -> int:
    integer, remainder = divmod(value.numerator, value.denominator)
    if remainder or integer < 0:
        raise ArithmeticError(f"CRT {label} is not a natural integer")
    return integer


def _literal_origin(origin: RationalOrigin, bits: Charge) -> int:
    bits(4 * origin.exponent + origin.d.bit_length() + origin.a.bit_length() + 8)
    return _natural_fraction(
        Fraction(origin.a * 10**origin.exponent + origin.c, origin.d), "origin"
    )


def _chart_value(chart: Chart, exponent: int, bits: Charge) -> int:
    bits(4 * exponent + 16)
    kind, leading, coordinate = chart
    base: int = 10**exponent
    return (
        leading * base + coordinate
        if kind == "Entry"
        else (leading + 1) * base - coordinate
    )


def _prefix_before_chart(
    data: GuardedCycle,
    phase: int,
    chart: Chart,
    contraction: CRTContraction,
    work: Charge,
) -> tuple[ClockAction, GroupingAction]:
    scale, constant = contraction.prefix(phase)
    group = contraction.group_prefix(phase)
    factor = contraction.power(phase)
    ca, cb, partial, seams = (
        group.cycles_scale,
        group.cycles_constant,
        group.prefix,
        group.seams,
    )
    for arc in phase_arcs(data, phase, work):
        if arc.chart == chart:
            return (
                ClockAction(scale, constant, phase),
                GroupingAction(
                    (ca.numerator, ca.denominator),
                    (cb.numerator, cb.denominator),
                    partial,
                    seams,
                    phase,
                ),
            )
        scale += arc.scale * factor
        constant += arc.constant
        ca += arc.cycles_scale * factor
        cb += arc.cycles_constant
        partial += arc.prefix
        seams += 1
    raise PermissionError("CRT chart is outside its guarded ordered phase")


def clock_at(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    index: int,
    work: Charge,
    bits: Charge,
) -> CRTClockObservation:
    if type(index) is not int or index < ORIGIN_INDEX:
        raise ValueError("CRT clock index is before the authenticated origin")
    clock.require_binding(source)
    selected = locate_crt_selection(
        clock, source, LiteralIndexQuery(index, work, bits), work, bits
    )
    with source.clock_workspace(nodes=24_576):
        contraction = CRTContraction(clock.data, work, bits)
        return _clock_at_selected(
            clock, source, index, work, bits, selected, contraction
        )


def _clock_at_selected(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    index: int,
    work: Charge,
    bits: Charge,
    selected: CRTSelection,
    contraction: CRTContraction,
) -> CRTClockObservation:
    data = clock.data
    base_exponent = ORIGIN_EXPONENT + PERIOD * selected.wraps
    bits(4 * (base_exponent + PERIOD) + index.bit_length() + 64)
    base = 10**base_exponent
    group = clock.cycle_group
    cycle_repetitions = (10 ** (PERIOD * selected.wraps) - 1) // (10**PERIOD - 1)
    cycles = (
        _natural_fraction(
            group.cycles_scale * 10**ORIGIN_EXPONENT * cycle_repetitions
            + group.cycles_constant * selected.wraps,
            "cycle grouping",
        )
        + clock.origin_group[0]
    )
    prefix = group.prefix * selected.wraps + clock.origin_group[1]
    seams = group.seams * selected.wraps + clock.origin_group[2]
    current, phase_group = _prefix_before_chart(
        data, selected.phase, selected.arc.chart, contraction, work
    )
    if (current.scale, current.constant) != (selected.scale, selected.constant):
        raise PermissionError("CRT selected prefix changed between demands")
    cycles += _natural_fraction(
        phase_group.cycles_scale * base + phase_group.cycles_constant, "prefix grouping"
    )
    prefix += phase_group.prefix
    seams += phase_group.seams
    selected_origin = _literal_origin(
        clock.origin(selected.wraps, selected.scale, selected.constant), bits
    )
    taken = index - selected_origin
    strict = _natural_fraction(
        selected.arc.scale * 10**selected.physical + selected.arc.constant - 1,
        "selected duration",
    )
    if not 0 <= taken <= strict:
        raise PermissionError("CRT selected cut escaped its physical sector")
    length = 10 // gcd(selected.sector.leading, 10)
    whole, partial = divmod(taken, length)
    cycles += whole
    prefix += partial
    represented = ORIGIN_INDEX - 1 + (selected_origin - ORIGIN_INDEX) + taken
    if represented != index - 1:
        raise PermissionError("CRT grouped source lost a physical transition")

    graph_key = (selected.phase, chart_order(selected.arc.chart))
    work(max(1, len(data.graph).bit_length()))
    row_index = (
        bisect_right(
            data.graph, graph_key, key=lambda item: (item[0], chart_order(item[1]))
        )
        - 1
    )
    if row_index < 0:
        raise PermissionError("CRT selected sector has no ordered source row")
    root_phase, root_chart = data.graph[row_index]
    row = source.clock_cycle(work).rows[row_index]
    stop_phase = root_phase + row.crossings
    if not 0 <= stop_phase <= PERIOD:
        raise PermissionError("CRT stop escaped the source cycle")
    next_phase, next_chart = data.graph[(row_index + 1) % len(data.graph)]
    if row_index + 1 == len(data.graph):
        next_phase += PERIOD
    expected_next: Chart = (
        ("Near", row.fork - 1, 1) if row.selected == "N" else ("Entry", row.fork, 0)
    )
    if next_phase != stop_phase or next_chart != expected_next:
        raise PermissionError("CRT stop does not lead to its ordered successor")
    stops: list[SectorArc] = []
    for arc in phase_arcs(data, stop_phase, work):
        if arc.fork != row.fork or chart_order(arc.chart) >= chart_order(next_chart):
            continue
        if stop_phase == root_phase and chart_order(arc.chart) < chart_order(
            root_chart
        ):
            continue
        stops.append(arc)
    if len(stops) != 1:
        raise PermissionError("CRT source row has no unique guarded terminal")
    terminal_arc = stops[0]
    increments = sector_child_increments(
        terminal_arc.chart[1],
        (-terminal_arc.terminal_headroom) % 10,
        terminal_arc.terminal_headroom,
    )
    work(1)
    child_target = -1 if row.selected == "N" else 0
    if (
        terminal_arc.chart[1] + 1 != row.fork
        or len(increments) != 2
        or -terminal_arc.terminal_headroom + increments[0 if row.selected == "N" else 1]
        != child_target
    ):
        raise PermissionError(
            "CRT terminal collar does not issue selected physical child"
        )
    root_action, _ = _prefix_before_chart(
        data, root_phase, root_chart, contraction, work
    )
    stop_action, _ = _prefix_before_chart(
        data, stop_phase, terminal_arc.chart, contraction, work
    )
    root_index = _literal_origin(
        clock.origin(selected.wraps, root_action.scale, root_action.constant), bits
    )
    stop_index = _literal_origin(
        clock.origin(selected.wraps, stop_action.scale, stop_action.constant), bits
    )
    root_exponent = base_exponent + root_phase
    stop_exponent = base_exponent + stop_phase
    bits(4 * stop_exponent + 64)
    stop_duration = _natural_fraction(
        terminal_arc.scale * 10**stop_exponent + terminal_arc.constant - 1,
        "terminal duration",
    )
    stop_index += stop_duration
    if not root_index <= index <= stop_index:
        raise PermissionError(
            "CRT stop and selected cut have different physical bounds"
        )
    stop = SourceStopObservation(
        _chart_value(root_chart, root_exponent, bits),
        (terminal_arc.chart[1] + 1) * 10**stop_exponent
        - terminal_arc.terminal_headroom,
        stop_index - root_index,
        index - root_index,
        row.crossings,
        stop_exponent,
        row.fork,
    )
    bits(4 * selected.physical + 64)
    cut = literal_cut(selected.cut, index, work, bits)
    value = cut.value()
    clock.require_binding(source)
    return CRTClockObservation(value, cycles, prefix, seams, represented, stop)
