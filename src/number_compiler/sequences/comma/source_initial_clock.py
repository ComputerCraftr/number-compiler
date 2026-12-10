"""Exact grouping and first stop from the admitted initial source chart."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from os import environ
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.comma.arithmetic import (
    comma_children,
    cycle_transfer,
    phase_prefix_displacement_from_transfer,
)
from number_compiler.sequences.comma.crt_origin_group import origin_group
from number_compiler.sequences.comma.crt_source_geometry import (
    Chart,
    SectorArc,
    SourceSectorGeometry,
)
from number_compiler.sequences.comma.source_clock_observation import ClockRead
from number_compiler.sequences.comma.source_cycle_candidate import SourceCycleRow
from number_compiler.sequences.comma.source_cycle_store import (
    SOURCE_PERIOD,
    SourceCycleLease,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    Position,
    descriptor_chart_value,
    descriptor_decimal_cut,
    source_cycle_stop_observation,
)
from number_compiler.sequences.comma.source_initial_action import (
    INITIAL_SOURCE,
    INITIAL_STOP_OFFSET,
    INITIAL_VALUE,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle


@dataclass(frozen=True, slots=True)
class _FirstForkAction:
    child: int
    previous: ClockRead
    receiving_row: SourceCycleRow
    receiving_source: Position
    receiving_exponent: int


def _checked_sector_successor(
    arc: SectorArc,
    leading: int,
    scale: int,
    children: tuple[int, ...],
    *,
    receiving: bool,
) -> tuple[Chart, int, int]:
    """Validate the directed successor shared by both bounded clock readers."""
    target = arc.target
    if target is None:
        raise PermissionError("receiving cut escaped its checked round")
    advance = arc.advance
    if advance not in (0, 1) or (advance, target[1]) <= (0, leading):
        message = (
            "receiving chart lost directed progress"
            if receiving
            else "initial clock lost its directed sector progress"
        )
        raise PermissionError(message)
    target_scale = scale * 10 if advance else scale
    if children != (target[1] * target_scale + target[2],):
        message = (
            "receiving chart lost its physical successor"
            if receiving
            else "initial clock lost its physical successor"
        )
        raise PermissionError(message)
    return target, target_scale, advance


def _cycle_source(row: SourceCycleRow) -> Position:
    if row.kind == "N":
        return "Near", row.digit - 1, 0, 1
    return "Entry", row.digit, 0, 0


def _first_fork_action(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
    *,
    collect: bool,
) -> _FirstForkAction | None:
    from number_compiler.sequences.comma.source_initial_action import (
        FIRST_POST_FORK_INDEX,
    )

    if index != FIRST_POST_FORK_INDEX:
        return None
    previous = _read_initial(source, index - 1, work, bits, collect=collect)
    first, receiving = source.clock_cycle_fork_prefix(work)
    first_source = _cycle_source(first)
    if (
        first_source != INITIAL_SOURCE
        or first.phase != ORIGIN_EXPONENT % SOURCE_PERIOD
        or previous.represented != index - 2
        or previous.stop[2] != INITIAL_STOP_OFFSET
        or previous.stop[6] != first.fork
        or previous.stop[5] != ORIGIN_EXPONENT + first.crossings
    ):
        raise PermissionError("initial source action does not meet cycle row zero")
    first_stop = source_cycle_stop_observation(
        source.clock_rounds(first, first_source, work),
        first_source,
        ORIGIN_EXPONENT,
        INITIAL_STOP_OFFSET,
        first.crossings,
        first.fork,
        first.selected,
        work,
        bits,
    )
    if (
        first_stop.source,
        first_stop.terminal,
        first_stop.duration,
        first_stop.cut_offset,
        first_stop.elapsed_decades,
        first_stop.stop_exponent,
        first_stop.fork_digit,
    ) != previous.stop:
        raise PermissionError("indexed first action differs from checked source stop")
    work(1)
    children = comma_children(first_stop.terminal)
    if len(children) != 2:
        raise PermissionError("indexed first action has no ordered fork")
    child = children[0 if first.selected == "N" else 1]
    receiving_source = _cycle_source(receiving)
    receiving_exponent = first_stop.stop_exponent
    source_value = descriptor_chart_value(receiving_source, receiving_exponent, bits)
    if receiving.phase != receiving_exponent % SOURCE_PERIOD or source_value != child:
        raise PermissionError("indexed successor does not match the selected child")
    source.require_active()
    return _FirstForkAction(
        child,
        previous,
        receiving,
        receiving_source,
        receiving_exponent,
    )


def first_post_fork_value(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> int | None:
    """Return the selected child at the one checked source-cycle seam."""
    if environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX") is not None:
        return None
    try:
        action = _first_fork_action(source, index, work, bits, collect=False)
    except BlockContextBudgetExceeded:
        return None
    return None if action is None else action.child


def _receiving_round_cut(
    source: IndexedSourceCycle,
    action: _FirstForkAction,
    offset: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> int | None:
    """Select a physical cut inside the checked receiving source round."""
    rounds = iter(
        source.clock_rounds(action.receiving_row, action.receiving_source, work)
    )
    recipe = next(rounds)
    if recipe[0][0].source != action.receiving_source:
        raise PermissionError("receiving round has a foreign source")
    duration, _ = descriptor_decimal_cut(
        *recipe, action.receiving_exponent, 0, charge_work=work, charge_bits=bits
    )
    if offset > duration:
        return None
    _, cut = descriptor_decimal_cut(
        *recipe, action.receiving_exponent, offset, charge_work=work, charge_bits=bits
    )
    source.require_active()
    return cut.value()


def receiving_round_value(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> int | None:
    """Read any available cut in the first checked post-fork round."""
    from number_compiler.sequences.comma.source_initial_action import (
        FIRST_POST_FORK_INDEX,
    )

    if environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX") is not None:
        return None
    offset = index - FIRST_POST_FORK_INDEX
    if not 0 < offset <= INITIAL_STOP_OFFSET:
        return None
    try:
        action = _first_fork_action(
            source, FIRST_POST_FORK_INDEX, work, bits, collect=False
        )
        assert action is not None
        return _receiving_round_cut(source, action, offset, work, bits)
    except BlockContextBudgetExceeded:
        return None


def first_post_fork_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead | None:
    """Read a checked first receiving-round cut and its exact next stop."""
    from number_compiler.sequences.comma.source_initial_action import (
        FIRST_POST_FORK_INDEX,
    )

    if environ.get("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX") is not None:
        return None
    offset = index - FIRST_POST_FORK_INDEX
    if not 0 <= offset <= INITIAL_STOP_OFFSET:
        return None
    try:
        with lease.checked_index() as source:
            action = _first_fork_action(
                source, FIRST_POST_FORK_INDEX, work, bits, collect=True
            )
            assert action is not None
            value = action.child
            cycles, prefix, seams = (
                action.previous.cycles,
                action.previous.prefix,
                action.previous.seams + 1,
            )
            if offset:
                result = _receiving_round_cut(source, action, offset, work, bits)
                if result is None:
                    return None
                value = result
                kind, leading, delta, coordinate = action.receiving_source
                if delta != 0:
                    raise PermissionError("receiving source has a foreign scale")
                chart: Chart = (kind, leading, coordinate)
                exponent = action.receiving_exponent
                scale = 10**exponent
                remaining = offset
                with source.clock_scratch() as scratch:
                    geometry = SourceSectorGeometry(
                        work, lambda nodes: scratch.reserve(nodes=nodes)
                    )
                    while True:
                        work(1)
                        bits(4 * exponent + 16)
                        kind, leading, coordinate = chart
                        entered = (
                            (leading + 1) * scale - coordinate
                            if kind == "Near"
                            else leading * scale + coordinate
                        )
                        arc, duration = geometry.physical_arc(chart, exponent, scale)
                        if duration.denominator != 1 or duration < 1:
                            raise PermissionError("receiving sector duration changed")
                        strict = int(duration) - 1
                        transfer = cycle_transfer(leading, entered % 10)
                        whole, partial = divmod(min(remaining, strict), transfer.period)
                        cycles += whole
                        prefix += partial
                        if remaining <= strict:
                            if (
                                value
                                != entered
                                + phase_prefix_displacement_from_transfer(
                                    transfer, remaining
                                )
                            ):
                                raise PermissionError(
                                    "receiving cut disagrees with its chart"
                                )
                            break
                        if arc.target is None:
                            raise PermissionError(
                                "receiving cut escaped its checked round"
                            )
                        terminal = (leading + 1) * scale - arc.terminal_headroom
                        target, target_scale, advance = _checked_sector_successor(
                            arc,
                            leading,
                            scale,
                            comma_children(terminal),
                            receiving=True,
                        )
                        seams += 1
                        remaining -= int(duration)
                        scale = target_scale
                        exponent += advance
                        chart = target
            next_stop = source_cycle_stop_observation(
                source.clock_rounds(
                    action.receiving_row,
                    action.receiving_source,
                    work,
                ),
                action.receiving_source,
                action.receiving_exponent,
                0,
                action.receiving_row.crossings,
                action.receiving_row.fork,
                action.receiving_row.selected,
                work,
                bits,
            )
            if next_stop.source != action.child or next_stop.cut_offset != 0:
                raise PermissionError("receiving row stop does not begin at the child")
            work(1)
            bits(
                value.bit_length()
                + sum(
                    value.bit_length()
                    for value in (
                        cycles,
                        prefix,
                        seams,
                        index - 1,
                        next_stop.source,
                        next_stop.terminal,
                        next_stop.duration,
                        offset,
                        next_stop.elapsed_decades,
                        next_stop.stop_exponent,
                        next_stop.fork_digit,
                    )
                )
            )
            lease.require_active()
            return ClockRead(
                value,
                cycles,
                prefix,
                seams,
                index - 1,
                (
                    next_stop.source,
                    next_stop.terminal,
                    next_stop.duration,
                    offset,
                    next_stop.elapsed_decades,
                    next_stop.stop_exponent,
                    next_stop.fork_digit,
                ),
                False,
            )
    except BlockContextBudgetExceeded:
        return None


# Comma_Symbolic_N2_Three_Decades checks this first fork after two crossings.
_FIRST_STOP_EXPONENT = ORIGIN_EXPONENT + 2


def read_initial_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead:
    """Follow the initial checked sector actions without acquiring future rounds."""
    with lease.checked_index() as source:
        result = _read_initial(source, index, work, bits, collect=True)
        lease.require_active()
        return result


def read_initial_value(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> int:
    """Project the checked initial action without acquiring clock prefix counts."""
    return _read_initial(source, index, work, bits, collect=False).value


def _read_initial(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
    *,
    collect: bool,
) -> ClockRead:
    offset = index - ORIGIN_INDEX
    if not 0 <= offset <= INITIAL_STOP_OFFSET:
        raise ValueError("clock cut is outside the admitted initial interval")
    revision = source.export_revision()
    recipe = source.initial_source_round((ORIGIN_EXPONENT, INITIAL_SOURCE), work)
    first, last = recipe[0][0], recipe[0][-1]
    if first.source != INITIAL_SOURCE or last.action != "Cross":
        raise PermissionError("initial clock has a foreign source or crossing")
    cycles, prefix, seams = origin_group(source, work, bits) if collect else (0, 0, 0)
    chart: Chart = ("Near", INITIAL_SOURCE[1], INITIAL_SOURCE[3])
    exponent = ORIGIN_EXPONENT
    scale = 10**exponent
    remaining, elapsed = offset, 0
    value = None
    represented = ORIGIN_INDEX - 1
    with source.clock_scratch() as scratch:
        geometry = SourceSectorGeometry(
            work, lambda nodes: scratch.reserve(nodes=nodes)
        )
        while exponent <= _FIRST_STOP_EXPONENT:
            work(1)
            bits(4 * exponent + 16)
            kind, leading, coordinate = chart
            boundary = (leading + 1) * scale
            entered = (
                boundary - coordinate
                if kind == "Near"
                else leading * scale + coordinate
            )
            arc, duration = geometry.physical_arc(chart, exponent, scale)
            if duration.denominator != 1 or duration < 1:
                raise PermissionError("initial clock has no exact sector duration")
            strict = int(duration) - 1
            if value is None:
                transfer = cycle_transfer(leading, entered % 10)
                if collect:
                    whole, partial = divmod(min(remaining, strict), transfer.period)
                    cycles += whole
                    prefix += partial
                if remaining <= strict:
                    represented += elapsed + remaining
                    value = entered + phase_prefix_displacement_from_transfer(
                        transfer, remaining
                    )
                else:
                    seams += int(collect)
                    remaining -= int(duration)

            terminal = boundary - arc.terminal_headroom
            children = comma_children(terminal)
            target, fork = arc.target, arc.fork
            if target is None:
                if (
                    value is None
                    or represented != index - 1
                    or elapsed + strict != INITIAL_STOP_OFFSET
                    or (offset == INITIAL_STOP_OFFSET and value != terminal)
                    or exponent != _FIRST_STOP_EXPONENT
                    or fork is None
                    or fork != leading + 1
                    or children != (boundary - 1, boundary)
                ):
                    raise PermissionError("initial clock missed its ordered first fork")
                if revision is None or source.export_revision() != revision:
                    raise PermissionError(
                        "initial clock lost its stable source revision"
                    )
                source.require_active()
                stop = (
                    INITIAL_VALUE,
                    terminal,
                    elapsed + strict,
                    offset,
                    exponent - ORIGIN_EXPONENT,
                    exponent,
                    fork,
                )
                return ClockRead(value, cycles, prefix, seams, represented, stop, False)

            target, target_scale, advance = _checked_sector_successor(
                arc, leading, scale, children, receiving=False
            )
            if (
                advance
                and exponent == ORIGIN_EXPONENT
                and (last.successor != ("Entry", target[1], 1, target[2]))
            ):
                raise PermissionError("initial clock differs from its checked crossing")
            elapsed += int(duration)
            chart, scale, exponent = target, target_scale, exponent + advance
    raise PermissionError("initial clock escaped its checked first fork")
