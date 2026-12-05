"""Ordered source-strip certification for the reflected decimal local rule."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.automata.slp_interval import (
    SLPNodeArena,
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as _policy_keys


@dataclass(frozen=True, slots=True)
class _Strip:
    length: int
    first: tuple[int, ...]
    last: tuple[int, ...]
    translates: bool
    first_bad: int | None = None
    last_bad: int | None = None


_EMPTY = _Strip(0, (), (), True)


def reflected_pair_digit(multiplier: int, left: int, middle: int, right: int) -> int:
    """Apply the two-tick digit equation to an ordered three-cell source."""
    first = multiplier * middle % 10 + multiplier * left // 10
    second = multiplier * right % 10 + multiplier * middle // 10
    return multiplier * first % 10 + multiplier * second // 10


def _join(multiplier: int, left: _Strip, right: _Strip) -> _Strip:
    if not left.length:
        return right
    if not right.length:
        return left
    seam = left.last + right.first
    start = len(left.last)
    bad: list[int] = []
    if left.first_bad is not None and left.last_bad is not None:
        bad.extend((left.first_bad, left.last_bad))
    if right.first_bad is not None and right.last_bad is not None:
        bad.extend((left.length + right.first_bad, left.length + right.last_bad))
    for center in (start - 1, start):
        if 0 < center < len(seam) - 1:
            a, b, c = seam[center - 1 : center + 2]
            if reflected_pair_digit(multiplier, a, b, c) != c:
                bad.append(left.length - len(left.last) + center)
    return _Strip(
        left.length + right.length,
        (left.first + right.first)[:2],
        (left.last + right.last)[-2:],
        not bad,
        min(bad) if bad else None,
        max(bad) if bad else None,
    )


def _repeat(multiplier: int, value: _Strip, count: int) -> _Strip:
    result = _EMPTY
    while count:
        if count & 1:
            result = _join(multiplier, result, value)
        count >>= 1
        if count:
            value = _join(multiplier, value, value)
    return result


def analyze_translating_strip(
    arena: SLPNodeArena,
    root: int,
    multiplier: int,
    begin: int,
    end: int,
    ledger: ResourceLedger,
    scratch_owner: int,
) -> _Strip:
    """Check all local triples, including grammar joins, in one source interval."""
    if multiplier not in (2, 5):
        raise ValueError("unsupported reflected multiplier")
    length = arena.nodes[root].length
    if not 0 <= begin < end <= length:
        raise ValueError("source strip outside its grammar")
    bound = len(arena.nodes) + 1
    with ledger.reservation(scratch_owner, entries=4 * bound, nodes=12 * bound):

        def join(left: _Strip, right: _Strip) -> _Strip:
            return _join(multiplier, left, right)

        def repeat(value: _Strip, count: int) -> _Strip:
            return _repeat(multiplier, value, count)

        def terminal(digit: int) -> _Strip:
            return _Strip(1, (digit,), (digit,), True)

        summaries = fold_slp_dag(
            arena,
            root,
            empty_value=_EMPTY,
            terminal_value=terminal,
            concatenate=join,
            repeat=repeat,
            on_reduce=lambda _node: ledger.bump(
                _policy_keys.REFLECTED_STRIP_GUARD_NODES
            ),
        )
        result = fold_slp_interval(
            arena,
            root,
            begin,
            end,
            identity=_EMPTY,
            length=lambda node: arena.nodes[node].length,
            full_value=lambda node, _reverse: summaries[node],
            compose=join,
            repeat=repeat,
            on_visit=lambda: ledger.bump(
                _policy_keys.REFLECTED_STRIP_GUARD_INTERVAL_VISITS
            ),
        )
    ledger.bump(
        _policy_keys.REFLECTED_STRIP_GUARD_ADMISSIONS
        if result.translates
        else _policy_keys.REFLECTED_STRIP_GUARD_REFUSALS
    )
    return result


def translated_source_range(
    lowest_chart: int, highest_chart: int, pairs: int, begin: int, end: int
) -> tuple[int, int] | None:
    """Pull an inclusive MSD chart range into the checked source interval."""
    if lowest_chart - pairs < begin or highest_chart + pairs >= end:
        return None
    return lowest_chart + pairs, highest_chart + pairs + 1


def constant_translates(multiplier: int, digit: int) -> bool:
    """Check the only seam of a uniform repeat."""
    return reflected_pair_digit(multiplier, digit, digit, digit) == digit
