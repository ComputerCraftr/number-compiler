"""Pair misaligned directed spatial ranges without unfolding shared nodes."""

from __future__ import annotations

from math import lcm
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.slp_walks import symbol_at

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.resources.owned_memo import LedgerReservation

# The offsets refer to finite spatial source ranges, in their own directed
# frames. No generation, temporal occurrence or countdown is an identity.
_Key = tuple[int, int, int, int, int]


_SPATIAL_PAIRED_COLUMNS = "xor_rev8_spatial_paired_columns"


def pair_intervals(
    arena: LedgerSLPArena,
    root: int,
    work: LedgerReservation,
    scratch: int,
    *,
    max_ranges: int,
    leaf_width: int,
) -> int | None:
    """Preflight a synchronized range DAG, then publish its paired grammar."""

    def normalize(
        node_id: int, offset: int, length: int, reverse: bool
    ) -> tuple[int, int]:
        while True:
            node = arena.nodes[node_id]
            if node.kind == "REPEAT":
                size = arena.nodes[node.child].length
                offset %= size
                if offset + length <= size:
                    node_id = node.child
                    continue
            elif node.kind == "CONCAT":
                first, second = (
                    (node.right, node.left) if reverse else (node.left, node.right)
                )
                size = arena.nodes[first].length
                if offset >= size:
                    node_id, offset = second, offset - size
                    continue
                if offset + length <= size:
                    node_id = first
                    continue
            return node_id, offset

    def key(a: int, x: int, b: int, y: int, size: int) -> _Key:
        a, x = normalize(a, x, size, False)
        b, y = normalize(b, y, size, True)
        return a, x, b, y, size

    def plan(k: _Key) -> tuple[tuple[_Key, int], ...]:
        a, x, b, y, size = k
        if size <= leaf_width:
            return ()
        na, nb = arena.nodes[a], arena.nodes[b]
        # Both repeat directions are periodic, even with unequal offsets.
        # Retain one common spatial motif and compose the remaining extent.
        if na.kind == nb.kind == "REPEAT":
            period = lcm(arena.nodes[na.child].length, arena.nodes[nb.child].length)
            copies, tail = divmod(size, period)
            if copies >= 2:
                first = (key(a, x, b, y, period), copies)
                return (first, (key(a, x, b, y, tail), 1)) if tail else (first,)
        splits: list[int] = []
        if na.kind == "CONCAT":
            splits.append(arena.nodes[na.left].length - x)
        if nb.kind == "CONCAT":
            splits.append(arena.nodes[nb.right].length - y)
        if not splits:
            if na.kind == "REPEAT":
                splits.append(arena.nodes[na.child].length - x)
            if nb.kind == "REPEAT":
                splits.append(arena.nodes[nb.child].length - y)
        split = min(splits, default=size // 2)
        if not 0 < split < size:
            raise ValueError("misaligned spatial interval failed to shrink")
        return (
            (key(a, x, b, y, split), 1),
            (key(a, x + split, b, y + split, size - split), 1),
        )

    initial = key(root, 0, root, 0, arena.nodes[root].length)
    plans: dict[_Key, tuple[tuple[_Key, int], ...]] = {}
    order: list[_Key] = []
    ready: set[_Key] = set()
    tasks: list[tuple[_Key, bool, int]] = []

    def push(k: _Key, exit_: bool) -> None:
        charge = 8 + sum((v.bit_length() + 63) // 64 for v in k)
        work.reserve(nodes=charge)
        tasks.append((k, exit_, charge))

    push(initial, False)
    while tasks:
        k, exit_, charge = tasks.pop()
        work.release(nodes=charge)
        if k in ready:
            continue
        if exit_:
            ready.add(k)
            order.append(k)
            continue
        if k not in plans:
            if len(plans) >= max_ranges:
                return None
            children = plan(k)
            work.reserve(
                nodes=24
                + sum((v.bit_length() + 63) // 64 for v in k)
                + sum(
                    8
                    + sum((v.bit_length() + 63) // 64 for v in c)
                    + (copies.bit_length() + 63) // 64
                    for c, copies in children
                )
            )
            plans[k] = children
        push(k, True)
        for child, _ in reversed(plans[k]):
            if child not in ready:
                push(child, False)

    values: dict[_Key, int] = {}
    for k in order:
        children = plans[k]
        if children:
            values[k] = arena.concat_many(
                arena.repeat(values[c], n) for c, n in children
            )
        else:
            a, x, b, y, size = k
            with arena.ledger.reservation(scratch, nodes=4 * size):
                motif = tuple(
                    8 * symbol_at(arena, a, x + i)
                    + symbol_at(arena, b, arena.nodes[b].length - 1 - y - i)
                    for i in range(size)
                )
                values[k] = arena.word(motif)
            arena.ledger.bump(_SPATIAL_PAIRED_COLUMNS, size)
    return values[initial]
