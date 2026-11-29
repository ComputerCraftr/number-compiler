"""A four-state outer-18 reset admission for an issued folded source."""

from __future__ import annotations

from typing import NamedTuple

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.resources.owned_memo import LedgerReservation

# Negative values mark the first failed transition at position -value-1.
Run = tuple[int, int, int, int]
_IDENTITY: Run = (0, 1, 2, 3)
_REFUSED: Run = (-1, -1, -1, -1)
_ATOMS: dict[int, Run] = {
    0: (-1, 0, 0, -1),
    9: (2, 3, -1, -1),
    18: (1, -1, -1, 1),
}


class ResetWord(NamedTuple):
    width: int
    markers: int
    forward: Run
    reflected: Run
    reflected_without_center: Run


_EMPTY = ResetWord(0, 0, _IDENTITY, _IDENTITY, _IDENTITY)


def _join(left: Run, right: Run, width: int) -> Run:
    def after(state: int) -> int:
        if state < 0:
            return state
        target = right[state]
        return target - width if target < 0 else target

    return after(left[0]), after(left[1]), after(left[2]), after(left[3])


def _terminal(symbol: int) -> ResetWord:
    if symbol in (20, 21):
        return ResetWord(0, 1, _IDENTITY, _IDENTITY, _IDENTITY)
    action = _ATOMS.get(symbol, _REFUSED)
    return ResetWord(1, 0, action, action, _IDENTITY)


def _concatenate(left: ResetWord, right: ResetWord) -> ResetWord:
    reflected_inner = (
        _join(right.reflected_without_center, left.reflected, right.width - 1)
        if right.width
        else left.reflected_without_center
    )
    return ResetWord(
        left.width + right.width,
        left.markers + right.markers,
        _join(left.forward, right.forward, left.width),
        _join(right.reflected, left.reflected, right.width),
        reflected_inner,
    )


def _repeat(value: ResetWord, count: int) -> ResetWord:
    return binary_power(value, count, identity=_EMPTY, compose=_concatenate).value


def inverse_birth_reset_failure(
    arena: LedgerSLPArena,
    root: int,
    width: int,
    ledger: ResourceLedger,
    scratch_owner: int,
) -> int | None:
    """Read the first failing language position, or None on a certified source."""
    half = (width + 1) // 2
    if (
        width < 3
        or width % 2 != 1
        or arena.nodes[root].length != half + 2
        or symbol_at(arena, root, 0) != 20
        or symbol_at(arena, root, 1) != 18
        or symbol_at(arena, root, half + 1) != 21
    ):
        raise ValueError("inverse birth reset requires an issued odd outer-18 word")

    phase = 1
    for index in range(1, min(half, 4)):
        phase = _ATOMS.get(symbol_at(arena, root, index + 1), _REFUSED)[phase]
        if phase < 0:
            return index

    # Charge each selected task and summary before allocation. Unrelated
    # owner nodes do not belong to this source's reset-language fold.
    with LedgerReservation(ledger, scratch_owner) as scratch:
        scratch.reserve(nodes=112)
        actions = fold_slp_dag(
            arena,
            root,
            empty_value=_EMPTY,
            terminal_value=_terminal,
            concatenate=_concatenate,
            repeat=_repeat,
            on_schedule=lambda n: scratch.reserve(entries=n, nodes=2 * n),
            on_unschedule=lambda n: scratch.release(entries=n, nodes=2 * n),
            on_evaluate=lambda _node: scratch.reserve(entries=1, nodes=24),
        )
        summary = actions[root]
        if summary.width != half or summary.markers != 2:
            raise ValueError("inverse birth reset lost its folded source")
        ledger.bump(keys.REVERSE_Q19_INVERSE_SEPARATOR_SOURCE_NODES, len(actions))
        target = _join(summary.forward, summary.reflected_without_center, half)[0]
        if target == 1:
            return None
        if target >= 0:
            raise ValueError("inverse birth reset lost its terminal outer pair")
        return -target - 1
