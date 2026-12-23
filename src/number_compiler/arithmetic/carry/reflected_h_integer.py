"""Exact positional evaluation of a bounded LSD-first H-cell grammar."""

from __future__ import annotations

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.resources.ledger import LedgerReservation

# The scale carries exact width even for a block whose high cells are zero.
_Block = tuple[int, int]


def _join(low: _Block, high: _Block) -> _Block:
    return low[0] + low[1] * high[0], low[1] * high[1]


def _copies(block: _Block, count: int) -> _Block:
    result = (0, 1)
    while count:
        if count & 1:
            result = _join(result, block)
        count >>= 1
        if count:
            block = _join(block, block)
    return result


def h_cell_integer(arena: LedgerSLPArena, root: int, owner: int, max_bits: int) -> int:
    """Evaluate the admitted endpoint once per grammar node, reclaiming children."""
    arena.empty()
    if type(root) is not int or not 0 <= root < len(arena.nodes):
        raise ValueError("invalid H cell root")
    if 6644 * arena.nodes[root].length > 1000 * (max_bits + 7):
        raise ValueError("H cell extent exceeds its admitted bit envelope")

    with LedgerReservation(arena.ledger, owner) as scratch:

        def retain(_index: int) -> None:
            scratch.reserve(entries=1, nodes=1)

        def release(_index: int) -> None:
            scratch.release(entries=1, nodes=1)

        def payload(index: int) -> int:
            # Value and scale, with a second pair for the product workspace.
            return 4 * (1 + (7 * arena.nodes[index].length) // 64)

        values = fold_slp_dag(
            arena,
            root,
            empty_value=(0, 1),
            terminal_value=lambda digit: (digit, 100),
            concatenate=_join,
            repeat=_copies,
            on_schedule=lambda count: scratch.reserve(entries=count, nodes=count),
            on_unschedule=lambda count: scratch.release(entries=count, nodes=count),
            on_reference_entry=retain,
            on_reference_release=release,
            on_evaluate=lambda index: scratch.reserve(entries=1, nodes=payload(index)),
            on_value_release=lambda index: scratch.release(
                entries=1, nodes=payload(index)
            ),
            reclaim_values=True,
        )
        return values[root][0]
