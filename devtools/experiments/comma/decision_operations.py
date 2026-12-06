"""Fast cofactor operations for the comma source-first audit candidate.

All nodes, roots, terminals, and canonical interning remain owned by the
shared decision arena.  This development-only adapter uses its private
canonical partition interner because the public box interface expands this
small CRT action graph past the command budget.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Literal, Protocol, TypeVar, cast

from number_compiler.arithmetic.contracts.iterative_queries import defer_dependencies
from number_compiler.arithmetic.functions.decision import MultiTerminalDecisionArena

_DecisionRecord = (
    tuple[Literal["T"], object] | tuple[Literal["N"], int, tuple[tuple[int, int], ...]]
)
_ApplyState = tuple[int, ...]
_ChooseState = tuple[int, tuple[tuple[object, int], ...]]
_State = TypeVar("_State", bound=Hashable)


class _CanonicalPartitionInterner(Protocol):
    """Typed access to the existing arena interner; no second node owner."""

    def _node(self, level: int, child_masks: Mapping[int, int]) -> int: ...


@dataclass(frozen=True, slots=True)
class ArenaRoot:
    """A dev-only node handle bound to the arena that issued it."""

    arena: MultiTerminalDecisionArena = field(repr=False)
    node: int

    def __post_init__(self) -> None:
        if type(self.arena) is not MultiTerminalDecisionArena:
            raise TypeError("decision root requires its issuing arena")
        self.arena.decision_record(self.node)


def arena_root(arena: MultiTerminalDecisionArena, node: int) -> ArenaRoot:
    """Bind a locally constructed node ID to its one decision arena."""
    return ArenaRoot(arena, node)


def _unwrap_root(arena: MultiTerminalDecisionArena, root: ArenaRoot) -> int:
    if type(root) is not ArenaRoot:
        raise TypeError("decision operations require arena-owned roots")
    if root.arena is not arena:
        raise ValueError("decision root belongs to a different arena")
    arena.decision_record(root.node)
    return root.node


def _intern_partition(
    arena: MultiTerminalDecisionArena, level: int, child_masks: Mapping[int, int]
) -> int:
    return cast(_CanonicalPartitionInterner, arena)._node(level, child_masks)


def _record(arena: MultiTerminalDecisionArena, node: int) -> _DecisionRecord:
    return arena.decision_record(node)


def _branch(
    arena: MultiTerminalDecisionArena, node: int, ordered_level: int, value: int
) -> int:
    """Select a branch through the public immutable node view."""
    record = _record(arena, node)
    if record[0] == "T" or record[1] > ordered_level:
        return node
    if record[1] < ordered_level:
        raise ValueError("decision apply skipped an unresolved earlier level")
    bit = 1 << value
    for child, selector in record[2]:
        if selector & bit:
            return child
    raise AssertionError((node, ordered_level, value))


def _finish_partition(
    arena: MultiTerminalDecisionArena,
    level: int,
    state: _State,
    children: tuple[_State, ...],
    ready: bool,
    stack: list[tuple[_State, bool]],
    memo: dict[_State, int],
) -> None:
    """Schedule unresolved children or intern their ordered selector masks."""
    if not ready:
        defer_dependencies(stack, state, children, memo, lambda child: child)
        return
    by_child: dict[int, int] = {}
    for value, child_state in enumerate(children):
        child = memo[child_state]
        by_child[child] = by_child.get(child, 0) | (1 << value)
    memo[state] = _intern_partition(arena, level, by_child)


def decision_apply(
    arena: MultiTerminalDecisionArena,
    roots: Sequence[ArenaRoot],
    operation: Callable[[tuple[object, ...]], object],
) -> ArenaRoot:
    """Apply one terminal operation to same-arena roots in lockstep."""
    owned_roots = tuple(_unwrap_root(arena, root) for root in roots)
    if not owned_roots:
        raise TypeError("decision apply requires at least one arena-owned root")
    if not callable(operation):
        raise TypeError("decision apply operation must be callable")

    memo: dict[_ApplyState, int] = {}
    stack: list[tuple[_ApplyState, bool]] = [(owned_roots, False)]
    while stack:
        state, ready = stack.pop()
        if state in memo:
            continue
        records = tuple(_record(arena, root) for root in state)
        if all(record[0] == "T" for record in records):
            memo[state] = arena.terminal(
                operation(tuple(record[1] for record in records))
            )
            continue
        level = min(record[1] for record in records if record[0] == "N")
        coordinate = arena.order[level]
        children = tuple(
            tuple(_branch(arena, root, level, value) for root in state)
            for value in range(arena.domains[coordinate])
        )
        _finish_partition(arena, level, state, children, ready, stack, memo)
    return arena_root(arena, memo[owned_roots])


def _terminal_alphabet(
    arena: MultiTerminalDecisionArena,
    root: int,
    cache: dict[int, frozenset[object]],
) -> frozenset[object]:
    known = cache.get(root)
    if known is not None:
        return known
    pending: list[tuple[int, bool]] = [(root, False)]
    while pending:
        node, ready = pending.pop()
        if node in cache:
            continue
        record = _record(arena, node)
        if record[0] == "T":
            cache[node] = frozenset((record[1],))
        elif not ready:
            children = arena.children_of(node)
            pending.append((node, True))
            pending.extend((child, False) for child in children if child not in cache)
        else:
            cache[node] = frozenset().union(
                *(cache[child] for child in arena.children_of(node))
            )
    return cache[root]


def _split_choose_state(
    arena: MultiTerminalDecisionArena,
    state: _ChooseState,
    alphabet_cache: dict[int, frozenset[object]],
) -> tuple[int, tuple[_ChooseState, ...]]:
    selector, active_cases = state
    records = (_record(arena, selector),) + tuple(
        _record(arena, root) for _label, root in active_cases
    )
    level = min(record[1] for record in records if record[0] == "N")
    coordinate = arena.order[level]
    children: list[_ChooseState] = []
    for value in range(arena.domains[coordinate]):
        next_selector = _branch(arena, selector, level, value)
        possible = _terminal_alphabet(arena, next_selector, alphabet_cache)
        next_cases = tuple(
            (label, _branch(arena, root, level, value))
            for label, root in active_cases
            if label in possible
        )
        if not next_cases:
            raise AssertionError("selector cofactor has no matching case")
        children.append((next_selector, next_cases))
    return level, tuple(children)


def decision_choose(
    arena: MultiTerminalDecisionArena,
    selector: ArenaRoot,
    cases: Mapping[object, ArenaRoot],
) -> ArenaRoot:
    """Choose a continuation root and prune impossible selector cases."""
    selector_node = _unwrap_root(arena, selector)
    if not isinstance(cases, Mapping) or not cases:
        raise ValueError("decision selection requires at least one case")
    initial_cases = tuple(
        (label, _unwrap_root(arena, root)) for label, root in cases.items()
    )

    alphabet_cache: dict[int, frozenset[object]] = {}
    if _terminal_alphabet(arena, selector_node, alphabet_cache) != frozenset(cases):
        raise ValueError("decision cases must match selector terminals")
    start: _ChooseState = (selector_node, initial_cases)
    memo: dict[_ChooseState, int] = {}
    stack: list[tuple[_ChooseState, bool]] = [(start, False)]
    while stack:
        state, ready = stack.pop()
        if state in memo:
            continue
        selector_root, active_cases = state
        selector_record = _record(arena, selector_root)
        if selector_record[0] == "T":
            selected = dict(active_cases).get(selector_record[1])
            if selected is None:
                raise AssertionError("selector terminal has no continuation")
            memo[state] = selected
            continue
        level, children = _split_choose_state(arena, state, alphabet_cache)
        _finish_partition(arena, level, state, children, ready, stack, memo)
    return arena_root(arena, memo[start])


def decision_translate_coordinates(
    arena: MultiTerminalDecisionArena, root: ArenaRoot, shifts: Sequence[int]
) -> ArenaRoot:
    """Translate clock coordinates using the arena's existing reduction."""
    root_node = _unwrap_root(arena, root)
    shifts = tuple(shifts)
    if len(shifts) != arena.arity or any(type(value) is not int for value in shifts):
        raise ValueError("one exact coordinate shift per decision domain required")
    normalized = tuple(
        shift % domain for shift, domain in zip(shifts, arena.domains, strict=True)
    )
    memo: dict[int, int] = {}
    stack: list[tuple[int, bool]] = [(root_node, False)]
    while stack:
        node, ready = stack.pop()
        if node in memo:
            continue
        record = _record(arena, node)
        if record[0] == "T":
            memo[node] = arena.terminal(record[1])
            continue
        if not ready:
            children = arena.children_of(node)
            stack.append((node, True))
            stack.extend((child, False) for child in children if child not in memo)
            continue
        level = record[1]
        coordinate = arena.order[level]
        domain = arena.domains[coordinate]
        shift = normalized[coordinate]
        by_child: dict[int, int] = {}
        for child, old_mask in record[2]:
            translated_mask = 0
            for value in range(domain):
                if old_mask & (1 << ((value + shift) % domain)):
                    translated_mask |= 1 << value
            if translated_mask:
                mapped = memo[child]
                by_child[mapped] = by_child.get(mapped, 0) | translated_mask
        memo[node] = _intern_partition(arena, level, by_child)
    return arena_root(arena, memo[root_node])


__all__ = [
    "ArenaRoot",
    "arena_root",
    "decision_apply",
    "decision_choose",
    "decision_translate_coordinates",
]
