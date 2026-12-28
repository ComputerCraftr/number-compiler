"""Transactional final-inlet checkpoint for an existing temporal bank."""

from collections.abc import Callable

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.resources.lifecycle import cleanup_all


def advance_h_with_predecessor(
    arena: LedgerSLPArena,
    source_root: int,
    span: int,
    advance: Callable[[LedgerSLPArena, int, int], int],
    discard: Callable[[], None],
) -> tuple[int, int]:
    """Advance one dyadic span and retain the unnormalized final inlet."""
    if type(span) is not int or span < 1 or span & (span - 1):
        raise ValueError("padded H predecessor requires a dyadic span")
    checkpoint = len(arena.nodes)
    try:
        predecessor = source_root
        remaining = span - 1
        for bit in range(remaining.bit_length() - 1, -1, -1):
            if remaining & (1 << bit):
                predecessor = advance(arena, predecessor, 1 << bit)
        endpoint = advance(arena, predecessor, 1)
        return endpoint, predecessor
    except BaseException as error:
        try:
            cleanup_all(
                (lambda: arena.rollback_unpublished_suffix(checkpoint), discard)
            )
        except BaseException as cleanup_error:
            raise error from cleanup_error
        raise
