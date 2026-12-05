"""Source-issued leading-edge readout for one reflected packed-pair defect."""

from __future__ import annotations

import os
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.reflected_defect_ports import (
    edge_pair,
    pair_port,
    stationary_defect_arena,
)
from number_compiler.arithmetic.automata.reflected_translation import (
    reflected_pair_digit,
)
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.automata.symmetry_powering import (
    OrientedActionRef,
    OrientedFiniteActionArena,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as _policy_keys
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    growth_ports,
)

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


@dataclass(frozen=True, slots=True)
class _Pairs:
    length: int
    first: int
    last: int
    even: OrientedActionRef | None
    odd: OrientedActionRef | None


_EMPTY = _Pairs(0, 0, 0, None, None)


def _joined_action(
    arena: OrientedFiniteActionArena,
    before: OrientedActionRef | None,
    after: OrientedActionRef | None,
) -> OrientedActionRef | None:
    if before is None:
        return after
    if after is None:
        return before
    return arena.compose(before, after)


def _join(arena: OrientedFiniteActionArena, left: _Pairs, right: _Pairs) -> _Pairs:
    if not left.length:
        return right
    if not right.length:
        return left
    actions: list[OrientedActionRef | None] = []
    for offset in (0, 1):
        left_action = left.even if offset == 0 else left.odd
        right_offset = (offset - left.length) % 2
        right_action = right.even if right_offset == 0 else right.odd
        if (left.length - 1 - offset) % 2 == 0 and left.length > offset:
            seam = arena.leaf(10 * left.last + right.first)
            left_action = _joined_action(arena, left_action, seam)
        actions.append(_joined_action(arena, left_action, right_action))
    return _Pairs(left.length + right.length, left.first, right.last, *actions)


def _repeat(
    join: Callable[[_Pairs, _Pairs], _Pairs], value: _Pairs, count: int
) -> _Pairs:
    result = _EMPTY
    while count:
        if count & 1:
            result = join(result, value)
        count >>= 1
        if count:
            value = join(value, value)
    return result


def _source_defect(
    digits: tuple[int, ...], first_bad: int, last_bad: int, ledger: ResourceLedger
) -> int | None:
    """Find one packed cell whose replacement closes every failed triple."""
    width = len(digits)
    if last_bad - first_bad > 3:
        return None
    candidates: set[int] = set()
    for position in range(first_bad - 1, last_bad + 2):
        if 0 <= position < width:
            candidates.add((width - 1 - position) // 2)
    valid: list[int] = []
    for cell in candidates:
        ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_CANDIDATE_CELLS)
        lo, hi = width - 2 - 2 * cell, width - 1 - 2 * cell
        if lo < 3 or hi >= width - 3:
            continue
        if first_bad < lo - 1 or last_bad > hi + 1:
            continue
        for replacement in range(100):
            ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_REPLACEMENT_TRIALS)

            def digit(
                position: int,
                *,
                lo: int = lo,
                hi: int = hi,
                replacement: int = replacement,
            ) -> int:
                if position == lo:
                    return replacement // 10
                if position == hi:
                    return replacement % 10
                return digits[width - 1 - position]

            def checked(j: int) -> bool:
                ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_LOCAL_CHECKS)
                return reflected_pair_digit(
                    2, digit(j - 1), digit(j), digit(j + 1)
                ) == digit(j + 1)

            if all(
                checked(j) for j in range(max(4, lo - 1), min(width - 5, hi + 1) + 1)
            ):
                valid.append(cell)
                break
    return valid[0] if len(valid) == 1 else None


def issue_defect_edge(
    term: DoubleReverseTerm, phase: int, first_bad: int, last_bad: int
) -> tuple[int, int, int, int] | None:
    """Certify the one leading edge while admitting its original source strip."""
    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT") != "1":
        return None
    digits = term.source_digits
    cell = _source_defect(digits, first_bad, last_bad, term.resource_ledger)
    half = term.generation // 2
    if cell is None:
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_REFUSALS)
        return None
    target = cell - half
    left, right = growth_ports(phase, half)
    width = len(digits) + left + right
    if (
        target < half + 2
        or cell + half >= len(digits) // 2 - 2
        or term.source_adapter.width_bits(width) > term.max_state_bits
    ):
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_REFUSALS)
        return None
    first = len(digits) - 2 * cell
    last = len(digits) - 2 * (target + 1)
    nodes = term.source_arena.nodes
    grammar_work = sum(
        node.count.bit_length() for node in nodes if node.kind == "REPEAT"
    )
    # A range has at most two partial paths through each grammar level;
    # full siblings and binary repeat folds account for the remaining factor.
    bound = 8 * len(nodes) + 8 * grammar_work + 8 * len(digits).bit_length()
    try:
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=8 * bound + 1200, nodes=100 * bound + 2400
        ):
            arena = stationary_defect_arena(2)
            term.resource_ledger.bump(
                _policy_keys.REFLECTED_STRIP_DEFECT_KERNEL_TRANSITIONS, 1000
            )

            def join(left: _Pairs, right: _Pairs) -> _Pairs:
                term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_JOINS)
                return _join(arena, left, right)

            def repeat(value: _Pairs, count: int) -> _Pairs:
                return _repeat(join, value, count)

            def terminal(digit: int) -> _Pairs:
                return _Pairs(1, digit, digit, None, None)

            summaries = fold_slp_dag(
                term.source_arena,
                term.source_record.root,
                empty_value=_EMPTY,
                terminal_value=terminal,
                concatenate=join,
                repeat=repeat,
                on_reduce=lambda _node: term.resource_ledger.bump(
                    _policy_keys.REFLECTED_STRIP_DEFECT_NODES
                ),
            )
            middle = fold_slp_interval(
                term.source_arena,
                term.source_record.root,
                first,
                last,
                identity=_EMPTY,
                length=lambda node: term.source_arena.nodes[node].length,
                full_value=lambda node, _reverse: summaries[node],
                compose=join,
                repeat=repeat,
                on_visit=lambda: term.resource_ledger.bump(
                    _policy_keys.REFLECTED_STRIP_DEFECT_INTERVAL_VISITS
                ),
            )
            inlet = pair_port(2, digits[2 * cell] + 10 * digits[2 * cell + 1])
            if middle.even is not None:
                inlet = arena.apply(middle.even, inlet)
            pair = edge_pair(2, digits[2 * target] + 10 * digits[2 * target + 1], inlet)
    except BlockContextBudgetExceeded:
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_REFUSALS)
        return None
    position = 2 * target + half + right
    term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_DEFECT_ADMISSIONS)
    return phase, position, width, pair
