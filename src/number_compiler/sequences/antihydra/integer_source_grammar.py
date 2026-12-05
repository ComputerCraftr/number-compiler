"""Source-owned binary grammar for the opening Antihydra arithmetic run."""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.carry.alternating_source import (
    project_alternating_return,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import LedgerReservation

_Response = tuple[tuple[int, int], ...]


def _rewrite(
    arena: SLPArena,
    root: int,
    states: int,
    initial: int,
    transition: Callable[[int, int], tuple[int, int]],
    reserve_bits: Callable[[int], None],
) -> tuple[int, int]:
    """Compose finite carry responses in source order across an SLP."""
    empty = arena.empty()
    identity = tuple((empty, state) for state in range(states))

    def terminal(digit: int) -> _Response:
        if digit not in (0, 1):
            raise ValueError("source grammar is not binary")
        result: list[tuple[int, int]] = []
        for state in range(states):
            output, carry = transition(state, digit)
            if output not in (0, 1) or not 0 <= carry < states:
                raise ArithmeticError("binary carry transition escaped its state set")
            result.append((arena.terminal(output), carry))
        return tuple(result)

    def compose(left: _Response, right: _Response) -> _Response:
        return tuple(
            (arena.concat(first, right[middle][0]), right[middle][1])
            for first, middle in left
        )

    def repeat(action: _Response, count: int) -> _Response:
        result = identity
        power = action
        while count:
            if count & 1:
                result = compose(result, power)
            count >>= 1
            if count:
                power = compose(power, power)
        return result

    tasks = values = 0

    def scheduled(count: int) -> None:
        nonlocal tasks
        tasks += count
        reserve_bits(64 * states * (tasks + values + 2))

    def unscheduled(count: int) -> None:
        nonlocal tasks
        tasks -= count

    def evaluated(_node: int) -> None:
        nonlocal values
        values += 1
        reserve_bits(64 * states * (tasks + values + 2))

    result = fold_slp_dag(
        arena,
        root,
        empty_value=identity,
        terminal_value=terminal,
        concatenate=compose,
        repeat=repeat,
        on_schedule=scheduled,
        on_unschedule=unscheduled,
        on_evaluate=evaluated,
    )
    return result[root][initial]


def _multiply(
    arena: SLPArena,
    root: int,
    multiplier: int,
    carry: int,
    reserve_bits: Callable[[int], None],
) -> int:
    def step(state: int, digit: int) -> tuple[int, int]:
        following, output = divmod(multiplier * digit + state, 2)
        return output, following

    result, carry = _rewrite(arena, root, multiplier + 1, carry, step, reserve_bits)
    while carry:
        carry, digit = divmod(carry, 2)
        result = arena.concat(result, arena.terminal(digit))
    return result


def _drop(arena: SLPArena, root: int, count: int) -> int:
    length = arena.nodes[root].length
    if not 0 <= count <= length:
        raise ValueError("binary cut is outside the complete source")
    return fold_slp_interval(
        arena,
        root,
        count,
        length,
        identity=arena.empty(),
        length=lambda node: arena.nodes[node].length,
        full_value=lambda node, _reverse: node,
        compose=arena.concat,
        repeat=arena.repeat,
    )


def _center(arena: SLPArena, root: int, reserve_bits: Callable[[int], None]) -> int:
    """Pull back H - 1, modifying only the first nonzero copy of a repeat."""
    empty = arena.empty()
    tasks = values = 0

    def terminal(digit: int) -> tuple[bool, int]:
        if digit not in (0, 1):
            raise ValueError("source grammar is not binary")
        return bool(digit), arena.terminal(1 - digit)

    # Fold both the untouched source and its pending-borrow image together.
    def atom(digit: int) -> tuple[int, bool, int]:
        found, changed = terminal(digit)
        return arena.terminal(digit), found, changed

    def join(
        left: tuple[int, bool, int], right: tuple[int, bool, int]
    ) -> tuple[int, bool, int]:
        source = arena.concat(left[0], right[0])
        changed = arena.concat(left[2], right[0] if left[1] else right[2])
        return source, left[1] or right[1], changed

    def repeat(part: tuple[int, bool, int], count: int) -> tuple[int, bool, int]:
        source = arena.repeat(part[0], count)
        changed = (
            arena.concat(part[2], arena.repeat(part[0], count - 1))
            if part[1] and count
            else arena.repeat(part[2], count)
        )
        return source, part[1] and count > 0, changed

    def scheduled(count: int) -> None:
        nonlocal tasks
        tasks += count
        reserve_bits(256 * (tasks + values + 2))

    def unscheduled(count: int) -> None:
        nonlocal tasks
        tasks -= count

    def evaluated(_node: int) -> None:
        nonlocal values
        values += 1
        reserve_bits(256 * (tasks + values + 2))

    reduced = fold_slp_dag(
        arena,
        root,
        empty_value=(empty, False, empty),
        terminal_value=atom,
        concatenate=join,
        repeat=repeat,
        on_schedule=scheduled,
        on_unschedule=unscheduled,
        on_evaluate=evaluated,
    )
    original, found, result = reduced[root]
    if original != root:
        raise ValueError("source grammar lost its ordered identity")
    if not found:
        raise ValueError("complete positive physical source required")
    return result


def opening_odd_run_value(
    ledger: ResourceLedger, scratch: RunArithmeticWorkspace, returns: int
) -> int | None:
    """Read the source-8 opening run after exact binary-carry admission.

    The first two even-source ticks contract to one multiplication by nine.
    The complete centered source determines the next two-tick run and exact
    receiving unit. Only this bounded opening is admitted.
    """
    if returns not in (3, 4):
        return None
    if scratch.ledger is not ledger or not scratch.active:
        raise ValueError("opening source needs its owner's active scratch")
    # The only grammar input is the four-bit fixed seed. This reservation owns
    # the bounded source grammar, its carry summaries, and receiving workspace.
    grammar_nodes = 256
    with LedgerReservation(ledger, scratch.owner) as reservation:
        reservation.reserve(nodes=grammar_nodes)
        arena = SLPArena()
        extra_nodes = 0
        try:

            def reserve_bits(bits: int) -> None:
                nonlocal extra_nodes
                if len(arena.nodes) + 16 > grammar_nodes:
                    raise BlockContextBudgetExceeded(
                        "opening binary source exceeds its reservation"
                    )
                required = (bits + 63) // 64
                if required > extra_nodes:
                    reservation.reserve(nodes=required - extra_nodes)
                    extra_nodes = required

            source = arena.concat(arena.repeat(arena.terminal(0), 3), arena.terminal(1))
            after_two = _drop(arena, _multiply(arena, source, 9, 0, reserve_bits), 2)
            centered = _center(arena, after_two, reserve_bits)
            precision = 16
            projected = project_alternating_return(
                arena, centered, precision, reserve_bits=reserve_bits
            )
            q = projected.exponent
            if q != 2 or arena.nodes[centered].length + 2 - q > precision:
                raise ArithmeticError("opening source lost its exact odd-run guard")
            requested = returns - 2
            gain = 3 if requested == 2 else 1
            return (projected.unit << (q - requested)) * gain + 1
        finally:
            arena.clear()
