"""Ordered interval folds over shared CONCAT/REPEAT grammars."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from typing import Protocol, TypeVar

from number_compiler.arithmetic.automata.slp import SLPNode
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

_FoldValue = TypeVar("_FoldValue")


class SLPNodeArena(Protocol):
    """Read-only node view accepted by shared spatial SLP folds."""

    @property
    def nodes(self) -> Sequence[SLPNode]: ...


def equal_padded_slp_intervals(
    arena: SLPNodeArena,
    left: int,
    right: int,
    left_start: int,
    right_start: int,
    count: int,
    *,
    max_work: int,
    on_work: Callable[[], None] | None = None,
) -> bool:
    """Compare exact ordered intervals, treating coordinates outside either word as zero.

    The caller owns the arena and reserves space for the bounded worklist and
    memo. Every visit and descent consumes budget before it can expand.
    """
    values = (left, right, left_start, right_start, count, max_work)
    if any(type(value) is not int for value in values):
        raise TypeError("SLP comparison coordinates and budget must be integers")
    if count < 0 or max_work < 0:
        raise ValueError("SLP comparison count and budget must be nonnegative")
    nodes = arena.nodes
    if not 0 <= left < len(nodes) or not 0 <= right < len(nodes):
        raise ValueError("SLP comparison root is invalid")
    if getattr(arena, "node_storage_poisoned", False):
        raise ValueError("SLP comparison arena is stale")
    remaining = max_work

    def charge() -> None:
        nonlocal remaining
        if remaining == 0:
            raise BlockContextBudgetExceeded(
                "SLP interval comparison exhausted its work budget"
            )
        if on_work is not None:
            on_work()
        remaining -= 1

    def reduce(root: int, start: int, size: int) -> tuple[int, int]:
        while root >= 0 and start >= 0 and start + size <= nodes[root].length:
            charge()
            node = nodes[root]
            if node.kind == "CONCAT":
                middle = nodes[node.left].length
                if start + size <= middle:
                    root = node.left
                    continue
                if start >= middle:
                    root, start = node.right, start - middle
                    continue
            elif node.kind == "REPEAT":
                length = nodes[node.child].length
                if length <= 0:
                    raise ValueError("SLP repeat has an empty child")
                offset = start % length
                if offset + size <= length:
                    root, start = node.child, offset
                    continue
            break
        if root >= 0 and (start + size <= 0 or start >= nodes[root].length):
            return -1, 0
        return root, start

    charge()
    tasks = [(left, left_start, right, right_start, count)]
    visited: set[tuple[int, int, int, int, int]] = set()
    while tasks:
        charge()
        a, x, b, y, size = tasks.pop()
        if size == 0:
            continue
        a, x = reduce(a, x, size)
        b, y = reduce(b, y, size)
        if a == b and (a < 0 or x == y):
            continue
        key = (a, x, b, y, size)
        if key in visited:
            continue
        visited.add(key)
        if size == 1:
            left_digit = 0 if a < 0 else nodes[a].symbol
            right_digit = 0 if b < 0 else nodes[b].symbol
            if (a >= 0 and nodes[a].kind != "TERM") or (
                b >= 0 and nodes[b].kind != "TERM"
            ):
                raise ValueError("SLP comparison did not reach a terminal")
            if left_digit != right_digit:
                return False
            continue
        split = size // 2
        charge()
        tasks.append((a, x, b, y, split))
        charge()
        tasks.append((a, x + split, b, y + split, size - split))
    return True


def fold_slp_dag(
    arena: SLPNodeArena,
    root: int,
    *,
    empty_value: _FoldValue,
    terminal_value: Callable[[int], _FoldValue],
    concatenate: Callable[[_FoldValue, _FoldValue], _FoldValue],
    repeat: Callable[[_FoldValue, int], _FoldValue],
    on_schedule: Callable[[int], None] | None = None,
    on_pending: Callable[[SLPNode], None] | None = None,
    on_reduce: Callable[[int], None] | None = None,
    on_evaluate: Callable[[int], None] | None = None,
    on_unschedule: Callable[[int], None] | None = None,
    reclaim_values: bool = False,
    on_reference_entry: Callable[[int], None] | None = None,
    on_reference_release: Callable[[int], None] | None = None,
    on_value_release: Callable[[int], None] | None = None,
    memo: dict[int, _FoldValue] | None = None,
) -> dict[int, _FoldValue]:
    """Reduce each reachable CONCAT/REPEAT SLP node in child-first order.

    ``on_pending`` observes each unresolved worklist pop; composite nodes are
    observed once before their children and once when their children are ready.
    ``on_reduce`` observes each node exactly once after its value is stored.
    ``on_schedule`` is called before every work item is appended, including the
    initial root task, so callers can reserve worklist capacity incrementally.
    ``on_evaluate`` precedes each result construction and dictionary insertion,
    so a consumer can reserve its actual summary payload before allocation.
    ``on_unschedule`` follows each worklist pop, including memo skips, and
    releases any live-task charge. If evaluation fails, queued tasks are
    cleared and their charge released before the exception is re-raised.
    With ``reclaim_values``, a charged depth-first, color-marked prewalk rejects
    cycles and counts each incoming child edge without assuming node IDs are
    topologically ordered. It preserves each shared child value until its
    final parent has consumed it, then releases that value exactly once. Only
    the root value remains in the returned map.
    Callbacks charge/release reference rows and values before/after their
    respective lifetime; the caller's reservation owns cleanup on failure.
    An optional memo may be reused for subroots of the same authenticated
    arena and reducer, within a single reservation. It is incompatible with
    reclamation; on failure all of its values are invalidated.
    """
    if type(root) is not int or not 0 <= root < len(arena.nodes):
        raise ValueError("SLP fold root is invalid")
    if type(reclaim_values) is not bool:
        raise TypeError("SLP value-reclamation selector must be Boolean")
    if not reclaim_values and any(
        callback is not None
        for callback in (on_reference_entry, on_reference_release, on_value_release)
    ):
        raise ValueError("SLP reclamation callbacks require value reclamation")
    if memo is not None and reclaim_values:
        raise ValueError("SLP memo cannot use value reclamation")
    values: dict[int, _FoldValue] = {} if memo is None else memo
    tasks: list[tuple[int, bool]] = []
    # Encode incoming-reference count and prewalk color in one integer:
    # 3 * count + {0: scheduled, 1: active, 2: complete}.
    remaining_uses: dict[int, int] = {}
    value: _FoldValue = empty_value
    children: tuple[int, ...] = ()

    def pop_task() -> tuple[int, bool]:
        item = tasks.pop()
        if on_unschedule is not None:
            on_unschedule(1)
        if type(item[0]) is not int or not 0 <= item[0] < len(arena.nodes):
            raise ValueError("SLP fold child is invalid")
        return item

    try:
        if reclaim_values:
            if on_reference_entry is not None:
                on_reference_entry(root)
            remaining_uses[root] = 0
            if on_schedule is not None:
                on_schedule(1)
            tasks.append((root, False))
            while tasks:
                node_id, exiting = pop_task()
                reference_state = remaining_uses[node_id]
                color = reference_state % 3
                uses = reference_state // 3
                if exiting:
                    if color != 1:
                        raise ValueError(
                            "SLP fold grammar has an invalid traversal state"
                        )
                    remaining_uses[node_id] = uses * 3 + 2
                    continue
                if color == 2:
                    continue
                if color != 0:
                    raise ValueError("SLP fold grammar contains a cycle")
                remaining_uses[node_id] = uses * 3 + 1
                node = arena.nodes[node_id]
                if node.kind == "CONCAT":
                    children = (node.left, node.right)
                elif node.kind == "REPEAT":
                    children = (node.child,)
                elif node.kind in ("EMPTY", "TERM"):
                    children = ()
                else:
                    raise ValueError("unknown SLP node kind")
                if on_schedule is not None:
                    on_schedule(1)
                tasks.append((node_id, True))
                for child in reversed(children):
                    if type(child) is not int or not 0 <= child < len(arena.nodes):
                        raise ValueError("SLP fold child is invalid")
                    if child in remaining_uses:
                        previous = remaining_uses[child]
                        child_color = previous % 3
                        if child_color == 1:
                            raise ValueError("SLP fold grammar contains a cycle")
                        child_uses = previous // 3 + 1
                        remaining_uses[child] = child_uses * 3 + child_color
                        if child_color == 0:
                            if on_schedule is not None:
                                on_schedule(1)
                            tasks.append((child, False))
                    else:
                        if on_reference_entry is not None:
                            on_reference_entry(child)
                        remaining_uses[child] = 3
                        if on_schedule is not None:
                            on_schedule(1)
                        tasks.append((child, False))

        if on_schedule is not None:
            on_schedule(1)
        tasks.append((root, False))
        while tasks:
            node_id, ready = pop_task()
            if node_id in values:
                continue
            node = arena.nodes[node_id]
            if on_pending is not None:
                on_pending(node)
            if not ready:
                if on_schedule is not None:
                    on_schedule(1)
                tasks.append((node_id, True))
                if node.kind == "CONCAT":
                    if on_schedule is not None:
                        on_schedule(1)
                    tasks.append((node.right, False))
                    if on_schedule is not None:
                        on_schedule(1)
                    tasks.append((node.left, False))
                elif node.kind == "REPEAT":
                    if on_schedule is not None:
                        on_schedule(1)
                    tasks.append((node.child, False))
                continue
            if on_evaluate is not None:
                on_evaluate(node_id)
            children = ()
            if node.kind == "EMPTY":
                value = empty_value
            elif node.kind == "TERM":
                value = terminal_value(node.symbol)
            elif node.kind == "CONCAT":
                value = concatenate(values[node.left], values[node.right])
                children = (node.left, node.right)
            elif node.kind == "REPEAT":
                value = repeat(values[node.child], node.count)
                children = (node.child,)
            else:
                raise ValueError("unknown SLP node kind")
            values[node_id] = value
            if on_reduce is not None:
                on_reduce(node_id)
            if reclaim_values:
                for child in children:
                    reference_state = remaining_uses[child]
                    child_color = reference_state % 3
                    remaining = reference_state // 3
                    if child_color != 2 or remaining < 1:
                        raise AssertionError("SLP child reference count is invalid")
                    if remaining == 1:
                        del remaining_uses[child]
                        del values[child]
                        if on_reference_release is not None:
                            on_reference_release(child)
                        if on_value_release is not None:
                            on_value_release(child)
                    else:
                        remaining_uses[child] = (remaining - 1) * 3 + child_color
        if reclaim_values:
            if len(values) != 1 or root not in values or len(remaining_uses) != 1:
                raise AssertionError("SLP value reclamation did not reduce to its root")
            if remaining_uses[root] != 2:
                raise AssertionError("SLP root reference state is invalid")
            del remaining_uses[root]
            if on_reference_release is not None:
                on_reference_release(root)
        return values
    except BaseException as error:
        # Callback and reducer failures leave no partial graph pinned by the
        # retained traceback. Caller-owned reservations still unwind normally.
        pending_count = len(tasks)
        tasks.clear()
        try:
            if on_unschedule is not None and pending_count:
                on_unschedule(pending_count)
        except BaseException as cleanup_error:
            values.clear()
            remaining_uses.clear()
            value = empty_value
            raise cleanup_error from error
        values.clear()
        remaining_uses.clear()
        value = empty_value
        raise


def _interval_pieces(
    node: SLPNode, lo: int, hi: int, length: Callable[[int], int]
) -> list[tuple[int, int, int, int]]:
    """Partition in source order and keep complete repetitions symbolic."""
    pieces: list[tuple[int, int, int, int]] = []
    if node.kind == "CONCAT":
        middle = length(node.left)
        if lo < middle:
            pieces.append((node.left, lo, min(hi, middle), 1))
        if hi > middle:
            pieces.append((node.right, max(lo - middle, 0), hi - middle, 1))
    elif node.kind == "REPEAT":
        child_length = length(node.child)
        if child_length < 1:
            raise ValueError("partial SLP repeat has no symbols")
        first, offset = divmod(lo, child_length)
        last, tail = divmod(hi, child_length)
        if first == last:
            pieces.append((node.child, offset, tail, 1))
        else:
            if offset:
                pieces.append((node.child, offset, child_length, 1))
                first += 1
            if last > first:
                pieces.append((node.child, 0, child_length, last - first))
            if tail:
                pieces.append((node.child, 0, tail, 1))
    else:
        raise ValueError("partial SLP interval is not a composite")
    return pieces


def fold_slp_interval(
    arena: SLPNodeArena,
    root: int,
    begin: int,
    end: int,
    *,
    identity: _FoldValue,
    length: Callable[[int], int],
    full_value: Callable[[int, bool], _FoldValue],
    compose: Callable[[_FoldValue, _FoldValue], _FoldValue],
    repeat: Callable[[_FoldValue, int], _FoldValue],
    reverse: bool = False,
    on_visit: Callable[[], None] | None = None,
    on_schedule: Callable[[int], None] | None = None,
    on_unschedule: Callable[[int], None] | None = None,
) -> _FoldValue:
    """Fold a symbol interval through shared CONCAT/REPEAT geometry.

    Optional callbacks reserve and release each pending traversal item.
    """
    if not 0 <= root < len(arena.nodes):
        raise ValueError("SLP interval root is invalid")
    if not 0 <= begin <= end <= length(root):
        raise ValueError("SLP interval is outside its encoded word")
    if (on_schedule is None) != (on_unschedule is None):
        raise ValueError("SLP interval needs both reservation callbacks")
    result = identity
    tasks: list[tuple[int, int, int, int]] = []

    def schedule(item: tuple[int, int, int, int]) -> None:
        if on_schedule is not None:
            on_schedule(1)
        try:
            tasks.append(item)
        except BaseException:
            if on_unschedule is not None:
                on_unschedule(1)
            raise

    schedule((root, begin, end, 1))
    try:
        while tasks:
            node_id, lo, hi, copies = tasks.pop()
            if on_unschedule is not None:
                on_unschedule(1)
            if lo == hi:
                continue
            node_length = length(node_id)
            if on_visit is not None:
                on_visit()
            if not 0 <= lo < hi <= node_length:
                raise ValueError("SLP summary interval escaped its region")
            if lo == 0 and hi == node_length:
                result = compose(result, repeat(full_value(node_id, reverse), copies))
                continue
            node = arena.nodes[node_id]
            pieces = _interval_pieces(node, lo, hi, length)
            ordered = pieces if reverse else reversed(pieces)
            if on_schedule is None:
                tasks.extend(ordered)
            else:
                for piece in ordered:
                    schedule(piece)
    finally:
        pending = len(tasks)
        tasks.clear()
        if on_unschedule is not None and pending:
            on_unschedule(pending)
    return result


def first_hit_slp_interval(
    arena: SLPNodeArena,
    root: int,
    begin: int,
    end: int,
    *,
    identity: _FoldValue,
    length: Callable[[int], int],
    full_value: Callable[[int], _FoldValue],
    compose: Callable[[_FoldValue, _FoldValue], _FoldValue],
    repeat: Callable[[_FoldValue, int], _FoldValue],
    hit: Callable[[_FoldValue], bool],
    on_schedule: Callable[[int], None],
    on_unschedule: Callable[[int], None],
    known_value: Callable[[int], bool] | None = None,
) -> tuple[_FoldValue, int, bool]:
    """Find a first absorbing prefix hit without refolding prefixes.

    The caller must establish ``hit(a) => hit(compose(a,b))`` for every
    admitted extension. Full blocks that cannot hit are consumed once;
    only a block whose endpoint hits is split. REPEAT splits use powered
    canonical actions. Locators and copy counts are traversal geometry,
    never fields of the folded action or its memo key.

    With a reservation-local memo predicate, an unknown full block is
    opened left-first. Publish its full action only after its demanded
    children have been consumed without a hit. Already-known blocks still
    skip/power as before. This prevents an early absorbing hit from
    opening an unrelated right subtree, without replaying shared copies.
    """
    if not 0 <= root < len(arena.nodes) or not 0 <= begin <= end <= length(root):
        raise ValueError("invalid first-hit interval")
    result = identity
    position = begin
    tasks: list[tuple[int, int, int, int]] = []

    def schedule(item: tuple[int, int, int, int]) -> None:
        on_schedule(1)
        try:
            tasks.append(item)
        except BaseException:
            on_unschedule(1)
            raise

    if hit(result):
        return result, position, True
    schedule((root, begin, end, 1))
    try:
        while tasks:
            node_id, lo, hi, copies = tasks.pop()
            on_unschedule(1)
            if copies == 0:
                # Completion marker for an unhit full block. Every child
                # now has a memoized action, so this folds just its seams.
                full_value(node_id)
                continue
            if lo == hi:
                continue
            size = length(node_id)
            if not 0 <= lo < hi <= size:
                raise ValueError("first-hit interval escaped its node")
            node = arena.nodes[node_id]
            if lo == 0 and hi == size:
                if (
                    known_value is not None
                    and node.kind in ("CONCAT", "REPEAT")
                    and not known_value(node_id)
                ):
                    if copies > 1:
                        schedule((node_id, 0, size, copies - 1))
                        schedule((node_id, 0, size, 1))
                    else:
                        schedule((node_id, 0, size, 0))
                        if node.kind == "CONCAT":
                            schedule((node.right, 0, length(node.right), 1))
                            schedule((node.left, 0, length(node.left), 1))
                        else:
                            schedule((node.child, 0, length(node.child), node.count))
                    continue
                candidate = compose(result, repeat(full_value(node_id), copies))
                if not hit(candidate):
                    result = candidate
                    position += size * copies
                    continue
                if copies > 1:
                    left = copies // 2
                    schedule((node_id, 0, size, copies - left))
                    schedule((node_id, 0, size, left))
                    continue
                if node.kind == "TERM":
                    if size != 1:
                        raise ValueError("nonunit first-hit terminal")
                    return candidate, position + 1, True
            elif copies != 1:
                raise ValueError("partial repeated first-hit interval")
            pieces = _interval_pieces(node, lo, hi, length)
            for piece in reversed(pieces):
                schedule(piece)
        if position != end:
            raise ArithmeticError("first-hit fold lost its interval extent")
        return result, position, False
    finally:
        pending = len(tasks)
        tasks.clear()
        if pending:
            on_unschedule(pending)
