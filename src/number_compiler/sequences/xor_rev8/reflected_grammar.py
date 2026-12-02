"""Pair a canonical octal word with its reflection without expanding repeats."""

from __future__ import annotations

from dataclasses import dataclass
from math import lcm

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.owned_memo import LedgerReservation

_LITERAL_WIDTH = 32
_MOTIF_WIDTH = 512
_PAIRED_WIDTH = 4096
_SEGMENT_LIMIT = 4096
_PAIRED_COLUMNS = "xor_rev8_spatial_paired_columns"


@dataclass(frozen=True, slots=True)
class _Segment:
    motif: tuple[int, ...]
    length: int


def _segments(
    arena: LedgerSLPArena, root: int, work: LedgerReservation
) -> list[_Segment]:
    """Collect bounded motifs and their exact logical extents in source order."""
    segments: list[_Segment] = []
    literal: list[int] = []
    work.reserve(nodes=1)
    pending = [root]

    def flush() -> None:
        if not literal:
            return
        work.reserve(nodes=len(literal) + 1)
        segments.append(_Segment(tuple(literal), len(literal)))
        work.release(nodes=len(literal))
        literal.clear()

    while pending:
        node = arena.nodes[pending.pop()]
        work.release(nodes=1)
        if len(segments) >= _SEGMENT_LIMIT:
            raise BlockContextBudgetExceeded("octal spatial segment limit exceeded")
        if node.kind == "CONCAT":
            work.reserve(nodes=2)
            pending.extend((node.right, node.left))
        elif node.kind == "TERM":
            work.reserve(nodes=1)
            literal.append(node.symbol)
            if len(literal) == _LITERAL_WIDTH:
                flush()
        elif node.kind == "REPEAT":
            flush()
            width = arena.nodes[node.child].length
            if not 0 < width <= _MOTIF_WIDTH:
                raise BlockContextBudgetExceeded("octal spatial motif is too wide")
            work.reserve(nodes=width + 1)
            motif = tuple(symbol_at(arena, node.child, i) for i in range(width))
            segments.append(_Segment(motif, node.length))
        elif node.kind != "EMPTY":
            raise ValueError("invalid octal spatial grammar")
    flush()
    return segments


def pair_reflected_word(arena: LedgerSLPArena, root: int, scratch_owner: int) -> int:
    """Encode each ordered column as 8 * source digit + reflected digit."""
    arena.empty()
    if arena.node_storage_poisoned:
        raise ValueError("octal spatial grammar lost its source binding")
    if type(root) is not int or not 0 <= root < len(arena.nodes):
        raise ValueError("octal spatial grammar root is invalid")
    work = LedgerReservation(arena.ledger, scratch_owner)
    try:
        segments = _segments(arena, root, work)
        left, right = 0, len(segments) - 1
        low = high = 0
        parts: list[int] = []
        while left < len(segments):
            a, b = segments[left], segments[right]
            a_width, b_width = len(a.motif), len(b.motif)
            length = min(a.length - low, b.length - high)
            period = lcm(a_width, b_width)
            concrete = min(length, period)
            if concrete > _PAIRED_WIDTH:
                raise BlockContextBudgetExceeded("octal paired motif is too wide")
            copies, tail = divmod(length, concrete)
            with arena.ledger.reservation(scratch_owner, nodes=4 * concrete):
                motif = tuple(
                    8 * a.motif[(low + i) % a_width]
                    + b.motif[-1 - (high + i) % b_width]
                    for i in range(concrete)
                )
                whole = arena.repeat(arena.word(motif), copies)
                part = arena.concat(whole, arena.word(motif[:tail]))
            arena.ledger.bump(_PAIRED_COLUMNS, concrete)
            work.reserve(nodes=4)
            parts.append(part)
            low += length
            high += length
            if low == a.length:
                left += 1
                low = 0
            if high == b.length:
                right -= 1
                high = 0
        return arena.concat_many(parts)
    finally:
        work.close()


def keep_low_columns(
    arena: LedgerSLPArena, root: int, length: int, scratch_owner: int
) -> int:
    """Keep a physical low prefix after checking the emitter's exact extent."""
    if not 0 <= length <= arena.nodes[root].length:
        raise ValueError("octal output extent is outside its grammar")
    work = LedgerReservation(arena.ledger, scratch_owner)
    try:
        parts: list[int] = []
        while length:
            node = arena.nodes[root]
            if length == node.length:
                work.reserve(nodes=4)
                parts.append(root)
                break
            if node.kind == "CONCAT":
                count = arena.nodes[node.left].length
                root = node.left
                if length > count:
                    work.reserve(nodes=4)
                    parts.append(node.left)
                    root = node.right
                    length -= count
            elif node.kind == "REPEAT":
                root = node.child
                copies, length = divmod(length, arena.nodes[root].length)
                work.reserve(nodes=4)
                parts.append(arena.repeat(root, copies))
            else:
                raise ValueError("octal output extent splits a terminal")
        return arena.concat_many(parts)
    finally:
        work.close()
