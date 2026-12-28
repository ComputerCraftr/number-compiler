"""Ledgered SLP interval, edge and adjacent-cell summaries."""

from collections.abc import Callable
from dataclasses import dataclass

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger


@dataclass(frozen=True, slots=True)
class _AdjacentCellSummary:
    """First/last inlet and all internal adjacent-cell outputs as an SLP."""

    first: int | None
    last: int | None
    internal: int


def cell_slp_interval(
    arena: LedgerSLPArena,
    root: int,
    start: int,
    end: int,
    *,
    on_work: Callable[[], None] | None = None,
) -> int:
    """Select a cell interval without enumerating CONCAT/REPEAT occurrences."""
    return fold_slp_interval(
        arena,
        root,
        start,
        end,
        identity=arena.empty_id,
        length=lambda node: arena.nodes[node].length,
        full_value=lambda node, _reverse: node,
        compose=arena.concat,
        repeat=arena.repeat,
        on_visit=on_work,
    )


def adjacent_cell_summary(
    source: LedgerSLPArena,
    root: int,
    emit_pair: Callable[[int, int], int],
    output: LedgerSLPArena,
    ledger: ResourceLedger,
    owner: int,
    *,
    reverse_output: bool = False,
    on_work: Callable[[], None] | None = None,
) -> _AdjacentCellSummary:
    """Apply a one-sided cell transducer to a shared SLP in graph order.

    CONCAT emits one boundary response and REPEAT creates one repeated bridge
    action. Neither operation visits the repeated physical occurrences.
    """
    empty = _AdjacentCellSummary(None, None, output.empty_id)

    def join(
        left: _AdjacentCellSummary, right: _AdjacentCellSummary
    ) -> _AdjacentCellSummary:
        if left.first is None:
            return right
        if right.first is None:
            return left
        assert left.last is not None and right.last is not None
        bridge = emit_pair(left.last, right.first)
        first, second = (
            (right.internal, left.internal)
            if reverse_output
            else (left.internal, right.internal)
        )
        return _AdjacentCellSummary(
            left.first,
            right.last,
            output.concat_many((first, bridge, second)),
        )

    def repeat(node: _AdjacentCellSummary, count: int) -> _AdjacentCellSummary:
        if node.first is None or count == 0:
            return empty
        if count == 1:
            return node
        assert node.last is not None
        bridge = emit_pair(node.last, node.first)
        unit = output.concat(bridge, node.internal)
        return _AdjacentCellSummary(
            node.first,
            node.last,
            output.concat(node.internal, output.repeat(unit, count - 1)),
        )

    # Charge each in-flight fold task and each retained node summary before
    # constructing the corresponding dictionaries. The output SLP nodes are
    # independently charged by the arena's canonical stores.
    with LedgerReservation(ledger, owner) as reserve:

        def reserve_slot(_node: int) -> None:
            if on_work is not None:
                on_work()
            reserve.reserve(entries=1, nodes=1)

        def pending(_node: object) -> None:
            if on_work is not None:
                on_work()

        def release_slot(_node: int) -> None:
            reserve.release(entries=1, nodes=1)

        values = fold_slp_dag(
            source,
            root,
            empty_value=empty,
            terminal_value=lambda cell: _AdjacentCellSummary(
                cell, cell, output.empty_id
            ),
            concatenate=join,
            repeat=repeat,
            on_schedule=reserve_slot,
            on_pending=pending if on_work is not None else None,
            on_unschedule=release_slot,
            on_evaluate=reserve_slot,
        )
        try:
            return values[root]
        finally:
            values.clear()


def slp_zero_edges(
    arena: LedgerSLPArena,
    root: int,
    ledger: ResourceLedger,
    owner: int,
    *,
    on_work: Callable[[], None] | None = None,
) -> tuple[int, int]:
    """Count zero edges without visiting grammar interior after a nonzero cell."""

    def edge(reverse: bool) -> int:
        count = 0
        # A repeat marker is reached only if its first child copy was all
        # zero. A completion marker authenticates a zero-only subtree, so a
        # shared DAG of zero cells never expands like a tree.
        visit, repeat_remainder, complete = range(3)
        tasks: list[tuple[int, int]] = []
        zero_nodes: set[int] = set()
        with LedgerReservation(ledger, owner) as reserve:

            def push(kind: int, value: int) -> None:
                reserve.reserve(entries=1, nodes=1)
                tasks.append((kind, value))

            try:
                push(visit, root)
                while tasks:
                    if on_work is not None:
                        on_work()
                    kind, value = tasks.pop()
                    reserve.release(entries=1, nodes=1)
                    if kind == repeat_remainder:
                        count += value
                        continue
                    if kind == complete:
                        if value not in zero_nodes:
                            reserve.reserve(entries=1, nodes=1)
                            zero_nodes.add(value)
                        continue
                    node_id = value
                    node = arena.nodes[node_id]
                    if node_id in zero_nodes:
                        count += node.length
                        continue
                    if node.kind == "EMPTY":
                        continue
                    if node.kind == "TERM":
                        if node.symbol != 0:
                            break
                        count += 1
                    elif node.kind == "CONCAT":
                        first, second = (
                            (node.right, node.left)
                            if reverse
                            else (node.left, node.right)
                        )
                        push(complete, node_id)
                        push(visit, second)
                        push(visit, first)
                    elif node.kind == "REPEAT":
                        push(complete, node_id)
                        push(
                            repeat_remainder,
                            (node.count - 1) * arena.nodes[node.child].length,
                        )
                        push(visit, node.child)
                    else:
                        raise ValueError("invalid SLP node kind")
            finally:
                tasks.clear()
                zero_nodes.clear()
        return count

    start = edge(False)
    return start, start if start == arena.nodes[root].length else edge(True)


def exact_periodic_cell_source(
    arena: LedgerSLPArena,
    cells: tuple[int, ...],
    parts: tuple[int, int, int] | None = None,
) -> int:
    """Compile a checked finite source without extending its fringe."""
    if parts is None:
        return arena.word(cells)
    left, right, period = parts
    size = len(cells)
    center = arena.repeat(
        arena.word(cells[left : left + period]), (size - left - right) // period
    )
    return arena.concat_many(
        (
            arena.word(cells[:left]),
            center,
            arena.word(cells[size - right :]) if right else arena.empty_id,
        )
    )


def single_cell_slp_emit(
    items: list[int],
    even: bool,
    ledger: ResourceLedger,
    owner: int,
    emit: Callable[[LedgerSLPArena, int, bool], int],
    serial: int,
) -> int:
    arena = LedgerSLPArena(ledger, f"reflected-h-single-{serial}", "reflected_h")
    try:
        return emit(arena, arena.word(items), even)
    finally:
        arena.dispose()


def normalize_reflected_cell_slp(
    arena: LedgerSLPArena,
    root: int,
    ledger: ResourceLedger,
    owner: int,
    *,
    on_work: Callable[[], None] | None = None,
) -> int:
    """Exact physical base-100 normalization on SLP roots, including 10 shifts."""
    width = arena.nodes[root].length
    start, suffix = slp_zero_edges(arena, root, ledger, owner, on_work=on_work)
    if start == width:
        return arena.terminal(0)
    end = width - suffix
    if start or end != width:
        root = cell_slp_interval(arena, root, start, end, on_work=on_work)
    if symbol_at(arena, root, 0, on_visit=on_work) % 10:
        return root
    # A one-decimal-digit shift is a radius-one action on base-100 cells.
    # Pair actions commute with SLP concatenation modulo the seam digit.
    summary = adjacent_cell_summary(
        arena,
        root,
        lambda left, right: arena.terminal(left // 10 + 10 * (right % 10)),
        arena,
        ledger,
        owner,
        on_work=on_work,
    )
    assert summary.last is not None
    if summary.last < 10:
        return summary.internal
    return arena.concat(summary.internal, arena.terminal(summary.last // 10))
