"""Source-first quiet EQ admission on the owner's folded grammar.

The four phase partial permutations preserve only the outer/inner carry
separator.  Admission certifies the complete reciprocal EQ endpoint, not a
modular collision.  The source owner binds this action to an issued root.
"""

from __future__ import annotations

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.resources.owned_memo import LedgerReservation

Phase = tuple[int, int]
IDENTITY: Phase = (15, 0)
ZERO: Phase = (0, 0)


def atom(symbol: int) -> Phase:
    # In order (1,0),(0,0),(0,1),(1,1), reset advances and EQ transmits.
    if symbol == 4:
        return 3, 1
    if symbol == 14:
        return 12, 1
    if symbol == 9:
        return 5, 0
    return IDENTITY if symbol in (19, 21) else ZERO


def join(left: Phase, right: Phase) -> Phase:
    mask, shift = left
    other, offset = right
    mask &= ((other >> shift) | (other << (4 - shift))) & 15
    return (mask, (shift + offset) & 3) if mask else ZERO


def repeat(value: Phase, count: int) -> Phase:
    # Four phase states: support stabilizes after one complete rotation orbit.
    # The exponent is spatial repetition geometry, not an occurrence ID.
    result = IDENTITY
    for _ in range(min(count, 4)):
        result = join(result, value)
    return (result[0], (value[1] * count) & 3) if result[0] else ZERO


def admits_even_eq_square(
    arena: LedgerSLPArena,
    root: int,
    width: int,
    ledger: ResourceLedger,
    scratch_owner: int,
) -> bool:
    """Certify quiet 9-field then physical all-9 from the source grammar."""
    if width < 8 or width & 1:
        return False
    count = width // 2
    if (
        arena.nodes[root].length != count + 2
        or symbol_at(arena, root, 0) != 19
        or symbol_at(arena, root, count + 1) != 21
        or symbol_at(arena, root, 1) != 4
    ):
        return False

    # Check marker multiplicity as a source guard, separately from the
    # semantic transfer. Extra internal markers cannot be silently erased.
    def terminal(symbol: int) -> tuple[Phase, int]:
        return atom(symbol), int(symbol in (19, 21))

    def concatenate(
        left: tuple[Phase, int], right: tuple[Phase, int]
    ) -> tuple[Phase, int]:
        return join(left[0], right[0]), min(3, left[1] + right[1])

    def repeated(value: tuple[Phase, int], count: int) -> tuple[Phase, int]:
        return repeat(value[0], count), min(3, value[1] * count)

    with LedgerReservation(ledger, scratch_owner) as scratch:
        actions = fold_slp_dag(
            arena,
            root,
            empty_value=(IDENTITY, 0),
            terminal_value=terminal,
            concatenate=concatenate,
            repeat=repeated,
            on_schedule=lambda n: scratch.reserve(entries=n, nodes=n),
            on_unschedule=lambda n: scratch.release(entries=n, nodes=n),
            on_evaluate=lambda _node: scratch.reserve(entries=1, nodes=4),
        )
        (mask, shift), markers = actions[root]
        ledger.bump(keys.REVERSE_Q19_INVERSE_SEPARATOR_SOURCE_NODES, len(actions))
        # Start phase 1 = exterior 00; either equal-port inner phase closes.
        return markers == 2 and bool(mask & 2) and not (shift & 1)
