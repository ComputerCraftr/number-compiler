"""Untrusted rank-free continuation candidate using a physical writer.

The graph must still be admitted by a native source-to-slot theorem before
this routine can serve as a production authority.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Literal, cast

from number_compiler.sequences.comma.boundary_quotient import (
    BoundaryState,
    boundary_state_signature,
)
from number_compiler.sequences.comma.future_live_graph import (
    ParsedLiveGraph,
    parse_live_graph_payload,
)
from number_compiler.sequences.comma.physical_writer_candidate import (
    physical_first_stop,
    source20_first_stop,
)
from number_compiler.sequences.comma.source_sector_candidate import PhysicalFragment


def physical_nth_candidate(
    payload: bytes,
    source: BoundaryState,
    exponent: int,
    index: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
) -> int:
    """Return one zero-based path value using an untrusted graph snapshot.

    Every queried boundary verifies the writer's physical terminal and both
    ordered child classes before returning a cut or taking the selected edge.
    """
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("physical continuation needs work and bit chargers")
    signature = boundary_state_signature(source)
    kind, digit, residue = signature
    if type(exponent) is not int or exponent < 5 or exponent % 924 != residue:
        raise ValueError("physical continuation exponent does not match the source")
    if type(index) is not int or index < 0:
        raise ValueError("physical continuation index must be a nonnegative integer")
    checked_graph = parse_live_graph_payload(payload, charge_work=charge_work)
    if boundary_state_signature(source) != signature:
        raise PermissionError("physical continuation source changed during snapshot")
    current = BoundaryState(cast(Literal["N", "Z"], kind), digit, residue)
    value = _nth_from_boundary(
        checked_graph, current, exponent, index, charge_work, charge_bits
    )
    if boundary_state_signature(source) != signature:
        raise PermissionError("physical continuation source changed during query")
    return value


def _nth_from_boundary(
    graph: ParsedLiveGraph,
    current: BoundaryState,
    exponent: int,
    index: int,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Callable[[PhysicalFragment | None, int], None] | None = None,
    observe_stop: Callable[[int, int, int, int, int, int, int], None] | None = None,
) -> int:
    while True:
        charge_work(1)
        charge_bits(index.bit_length() + exponent.bit_length() + 1)
        current_signature = boundary_state_signature(current)
        writer = physical_first_stop(
            current.kind,
            current.a,
            exponent,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        if writer.fork_digit is None:
            raise ValueError("physical terminal is a landmine, not a live fork")
        children = (
            BoundaryState("N", writer.fork_digit, writer.exponent % 924),
            BoundaryState("Z", writer.fork_digit, writer.exponent % 924),
        )
        _, selected = graph.select_ordered_source_child(
            current, children, charge_work=charge_work
        )
        if boundary_state_signature(current) != current_signature:
            raise PermissionError(
                "physical continuation source changed during selection"
            )
        if observe_stop is not None:
            observe_stop(
                writer.source,
                writer.terminal,
                writer.duration,
                min(index, writer.duration),
                writer.elapsed_decades,
                writer.exponent,
                writer.fork_digit,
            )
        if index <= writer.duration:
            if visit is not None:
                writer.visit_prefix(index, visit)
            return writer.at(index, charge_work=charge_work, charge_bits=charge_bits)
        if visit is not None:
            writer.visit_prefix(writer.duration, visit)
            visit(None, 1)
        index -= writer.duration + 1
        exponent = writer.exponent
        current = selected


def source20_nth_candidate(
    payload: bytes,
    index: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
) -> int:
    """Read an untrusted zero-based candidate from the initial value 20."""
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("physical continuation needs work and bit chargers")
    if type(index) is not int or index < 0:
        raise ValueError("physical continuation index must be a nonnegative integer")
    graph = parse_live_graph_payload(payload, charge_work=charge_work)
    return source20_from_graph(graph, index, charge_work, charge_bits)


def source20_from_graph(
    graph: ParsedLiveGraph,
    index: int,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Callable[[PhysicalFragment | None, int], None] | None = None,
    observe_stop: Callable[[int, int, int, int, int, int, int], None] | None = None,
) -> int:
    """Evaluate a source-20 query against an already checked graph snapshot."""
    prelude = source20_first_stop(charge_work=charge_work, charge_bits=charge_bits)
    digit = prelude.fork_digit
    if digit != 2 or prelude.exponent != 10:
        raise ArithmeticError("source-20 writer lost its first Fork control")
    north = BoundaryState("N", digit, 10)
    zero = BoundaryState("Z", digit, 10)
    north_class = graph.source_classes.lookup(north, charge_work=charge_work)
    zero_class = graph.source_classes.lookup(zero, charge_work=charge_work)
    if not graph.rows[north_class].live or graph.rows[zero_class].live:
        raise ValueError("source-20 first Fork has a different live slot")
    charge_bits(index.bit_length() + 1)
    if observe_stop is not None:
        observe_stop(
            prelude.source,
            prelude.terminal,
            prelude.duration,
            min(index, prelude.duration),
            prelude.elapsed_decades,
            prelude.exponent,
            digit,
        )
    if index <= prelude.duration:
        if visit is not None:
            prelude.visit_prefix(index, visit)
        return prelude.at(index, charge_work=charge_work, charge_bits=charge_bits)
    if visit is not None:
        prelude.visit_prefix(prelude.duration, visit)
        visit(None, 1)
    return _nth_from_boundary(
        graph,
        north,
        prelude.exponent,
        index - prelude.duration - 1,
        charge_work,
        charge_bits,
        visit,
        observe_stop,
    )
