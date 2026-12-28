"""Compile finite repeated H-cell blocks with their exact boundary seams."""

from __future__ import annotations

import os
from collections.abc import Callable, Generator
from contextlib import closing
from math import gcd
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.automata.cyclic_word_power import (
    CyclicWordPower,
    rotate_ring,
)
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_interval
from number_compiler.arithmetic.automata.slp_walks import iter_symbols, symbol_at
from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys

if TYPE_CHECKING:
    from .temporal_cone_ring_tiles import RingTileCoordinates


class ScratchReservation(Protocol):
    def acquire(self, entries: int = 1, nodes: int = 1) -> None: ...

    def try_acquire(self, entries: int, nodes: int) -> bool: ...

    def release(self, entries: int = 1, nodes: int = 1) -> None: ...


MAX_H_SOURCE_WALK_FRONTIER = 64


class _FringeWalkLimit(Exception):
    """Optional source walk exceeded its bounded task allowance."""


def _walk_periodic_fringes(
    arena: LedgerSLPArena,
    root: int,
    motif: int,
    left_len: int,
    right_start: int,
    scratch: ScratchReservation,
) -> tuple[bytes, bytes, tuple[int, ...]] | None:
    """Read ordered source intervals with a separately reserved finite frontier."""
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK") != "1":
        return None
    if arena.ledger.max_nodes is not None or arena.ledger.max_cache_entries is not None:
        arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_FALLBACKS)
        return None
    frontier_limit = MAX_H_SOURCE_WALK_FRONTIER
    if not scratch.try_acquire(frontier_limit, frontier_limit):
        arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_FALLBACKS)
        return None
    cells = arena.nodes[root].length
    motif_length = arena.nodes[motif].length
    digits = left_len + cells - right_start + motif_length
    task_limit = 8 * digits + 256
    held = 0
    tasks = 0
    nodes = 0

    def reserve() -> None:
        nonlocal held
        if held >= frontier_limit:
            raise _FringeWalkLimit
        held += 1

    def release(count: int) -> None:
        nonlocal held
        held -= count
        if held < 0:
            raise RuntimeError("H source walk released unowned tasks")

    def observe(is_node: bool) -> None:
        nonlocal tasks, nodes
        tasks += 1
        nodes += int(is_node)
        if tasks > task_limit:
            raise _FringeWalkLimit

    def walk(node: int, begin: int, end: int) -> Generator[int, None, None]:
        return iter_symbols(
            arena,
            node,
            begin=begin,
            end=end,
            on_task=observe,
            reserve_task=reserve,
            release_tasks=release,
        )

    try:
        try:
            with closing(walk(root, 0, left_len)) as symbols:
                left = bytes(symbols)
            # Both halos address the same authenticated root. Reuse only the
            # actual overlap; the unshared suffix still has its own walk.
            overlap = max(0, left_len - right_start)
            with closing(walk(root, max(left_len, right_start), cells)) as symbols:
                right = (
                    left[right_start:] + bytes(symbols) if overlap else bytes(symbols)
                )
            with closing(walk(motif, 0, motif_length)) as symbols:
                word = tuple(symbols)
        except _FringeWalkLimit:
            arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_FALLBACKS)
            return None
        arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_DIGITS, digits - overlap)
        return left, right, word
    finally:
        arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_TASKS, tasks)
        arena.ledger.bump(carry_keys.REFLECTED_H_SOURCE_WALK_NODES, nodes)
        scratch.release(frontier_limit, frontier_limit)


def advance_periodic_blocks_slp(
    arena: LedgerSLPArena,
    root: int,
    span: int,
    *,
    scratch: ScratchReservation,
    pair: Callable[[int, int], int],
    tile_from_slp: Callable[[LedgerSLPArena, int], int],
    publish: Callable[[LedgerSLPArena, int], int],
    middle: Callable[[int], int],
    cyclic_power: CyclicWordPower | None = None,
    ring_tiles: RingTileCoordinates | None = None,
    on_work: Callable[[], None] | None = None,
) -> int | None:
    """Power an exact repeated middle with phase-rotated inlet actions.

    Source grammar authority comes from an existing REPEAT node, never
    from inspecting a physical orbit or detecting a guessed period. Let
    the repeated motif have k cells. Dyadic block starts rotate by span
    modulo k, so their minimal *guaranteed* period is k/gcd(k,span).
    The one-sided cell action only reads neighboring blocks. This yields
    a finite cyclic ring of inlet effects plus bounded nonperiodic seams.
    The ring is composed with SLP REPEAT, not with occurrence iteration.

    This also handles the fringe/period/fringe grammar produced by an
    earlier jump. Uncertified or overly costly source shapes use the
    general exact overlapping-block compiler unchanged.
    """
    # This optional optimization has separate native and Python work paths.
    # A metered request uses the fully instrumented generic compiler until
    # every operation in this helper has its own incremental charge.
    if on_work is not None:
        return None
    cells = arena.nodes[root].length
    blocks = (cells + span - 1) // span
    if blocks <= 32 and (cyclic_power is None or cyclic_power.edges is None):
        return None
    # Find a complete REPEAT subtree and its exact offset without ever
    # descending into the subtree's physical occurrences. Bound this
    # search by DAG structure, not by the requested temporal horizon.
    pending: list[tuple[int, int]] = []
    if not scratch.try_acquire(1, 1):
        return None
    pending.append((root, 0))
    pending_charge = 1
    examined = 0
    selected: tuple[int, int, int] | None = None
    try:
        while pending:
            node_id, offset = pending.pop()
            pending_charge -= 1
            scratch.release()
            examined += 1
            if examined > 128:
                break
            node = arena.nodes[node_id]
            if node.kind == "REPEAT":
                if selected is None or node.length > selected[2]:
                    selected = (offset, node.child, node.length)
            elif node.kind == "CONCAT":
                if not scratch.try_acquire(2, 2):
                    return None
                pending_charge += 2
                left = (node.left, offset)
                right = (node.right, offset + arena.nodes[node.left].length)
                if arena.nodes[node.left].length < arena.nodes[node.right].length:
                    pending.extend((left, right))
                else:
                    pending.extend((right, left))
            elif node.kind not in ("EMPTY", "TERM"):
                raise ValueError("invalid SLP node kind")
    finally:
        pending.clear()
        if pending_charge:
            scratch.release(pending_charge, pending_charge)
    if selected is None:
        return None
    offset, motif, run_length = selected
    motif_length = arena.nodes[motif].length
    if not motif_length:
        return None
    # An authenticated repeated middle can be advanced as one circular
    # action. The finite seams remain exact and are swept separately.
    if (
        cyclic_power is not None
        and cyclic_power.edges is not None
        and span <= 1024
        and motif_length <= 32
        and run_length > span
    ):
        left_len = offset + span
        right_start = offset + run_length - span
        right_len = cells - right_start
        if (
            left_len <= 2048
            and right_len >= span
            and right_len + span <= 4096
            and right_start >= 0
            and left_len <= cells
        ):
            charge = 4 * (left_len + right_len + span + motif_length)
            if scratch.try_acquire(charge, charge):
                try:
                    intervals = _walk_periodic_fringes(
                        arena, root, motif, left_len, right_start, scratch
                    )
                    if intervals is None:
                        left_cells = bytes(
                            symbol_at(arena, root, i) for i in range(left_len)
                        )
                        # Both intervals use the same issued root. The suffix
                        # already read in the left halo needs no second walk.
                        overlap = max(0, left_len - right_start)
                        right_cells = left_cells[right_start:] + bytes(
                            symbol_at(arena, root, i)
                            for i in range(max(left_len, right_start), cells)
                        )
                        word = tuple(
                            symbol_at(arena, motif, i) for i in range(motif_length)
                        )
                        if (
                            os.environ.get(
                                "NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK"
                            )
                            == "1"
                        ):
                            arena.ledger.bump(
                                carry_keys.REFLECTED_H_SOURCE_POINT_DIGITS,
                                left_len + right_len + motif_length - overlap,
                            )
                    else:
                        left_cells, right_cells, word = intervals
                    rotation = (
                        cyclic_power.source_rotation(word)
                        if cyclic_power.splice is not None
                        else None
                    )
                    if rotation is not None and cyclic_power.splice is not None:
                        use_cones = (
                            os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_H_EDGE_CONES")
                            == "1"
                        )
                        if use_cones:
                            right_phase = (run_length - span) % motif_length
                            proposal = cyclic_power.splice(
                                left_cells, right_cells, bytes(word), span, right_phase
                            )
                        else:
                            proposal = cyclic_power.splice(
                                left_cells, right_cells, bytes(word), span
                            )
                        if proposal is None:
                            raise ValueError("native rotor rejected verified source")
                        if proposal is not None:
                            if type(proposal) is not tuple:
                                raise ValueError("invalid native rotor response")
                            packet = cast(tuple[object, ...], proposal)
                            if (
                                len(packet) != (11 if use_cones else 9)
                                or any(type(item) is not bytes for item in packet[:3])
                                or any(type(item) is not int for item in packet[3:])
                            ):
                                raise ValueError("invalid native rotor response")
                            left_out = cast(bytes, packet[0])
                            right_out = cast(bytes, packet[1])
                            rotor_pointed = cast(bytes, packet[2])
                            expected = bytes(rotate_ring(word, (rotation + 1) * span))
                            cone_used = packet[9] if use_cones else 0
                            halo_comparisons = packet[10] if use_cones else 0
                            if use_cones and (
                                cone_used not in (0, 1)
                                or type(halo_comparisons) is not int
                                or not 1 <= halo_comparisons <= 2 * span
                                or (cone_used == 1 and halo_comparisons != 2 * span)
                            ):
                                raise ValueError("invalid native rotor cone accounting")
                            if cone_used == 1:
                                groups, remainder = divmod(span, 4)
                                zero_retired = (
                                    2 * groups * (groups - 1) + groups * remainder
                                )
                                initial_zeroes = 0
                                left_prefix = left_len - span
                                while (
                                    initial_zeroes < left_prefix
                                    and left_cells[initial_zeroes] == 0
                                ):
                                    initial_zeroes += 1
                                visits = (
                                    span * (left_len + right_len - 2 * span)
                                    + span * (span + 1)
                                    - zero_retired
                                    - span * initial_zeroes
                                )
                            else:
                                visits = (
                                    span * (left_len + right_len)
                                    + span * (span + 1) // 2
                                )
                            if (
                                len(left_out) != left_len
                                or len(right_out) != right_len
                                or any(value >= 100 for value in left_out + right_out)
                                or rotor_pointed != expected
                                or packet[3] != 1
                                or packet[4] != span - 1
                                or packet[5] != span.bit_length()
                                or packet[6] != span
                                or packet[7] != visits
                                or packet[8] != 2 * len(word) * rotation
                            ):
                                raise ValueError(
                                    "invalid native rotor accounting or seam"
                                )
                            if use_cones:
                                arena.ledger.bump(
                                    carry_keys.REFLECTED_H_ROTOR_CONE_HALO_COMPARISONS,
                                    cast(int, halo_comparisons),
                                )
                                arena.ledger.bump(
                                    carry_keys.REFLECTED_H_ROTOR_CONE_SPLICES
                                    if cone_used == 1
                                    else carry_keys.REFLECTED_H_ROTOR_CONE_FALLBACKS
                                )
                            cyclic_power.splice_hits += 1
                            cyclic_power.splice_compositions += span.bit_length()
                            cyclic_power.splice_edge_cells += visits
                            cyclic_power.splice_source_cells += (
                                left_len + right_len + len(word)
                            )
                            cyclic_power.splice_stack_array_bytes += 2 * 4096 + 3 * 32
                            cyclic_power.splice_witness_comparisons += (
                                2 * len(word) * rotation
                            )
                            cyclic_power.native_steps += 1
                            cyclic_power.native_skipped += span - 1
                            cyclic_power.local_cells += visits
                            turns, tail = divmod(run_length - span, len(rotor_pointed))
                            middle_root = arena.repeat(
                                arena.word(tuple(rotor_pointed)), turns
                            )
                            if tail:
                                middle_root = arena.concat(
                                    middle_root, arena.word(tuple(rotor_pointed[:tail]))
                                )
                            return arena.concat_many(
                                (
                                    arena.word(tuple(left_out)),
                                    middle_root,
                                    arena.word(tuple(right_out)),
                                )
                            )
                    left_out, right_out = cyclic_power.edges(
                        left_cells, right_cells, span
                    )
                    if len(left_out) != left_len or len(right_out) != right_len:
                        raise ValueError("invalid native periodic edge response")
                    target, phase = cyclic_power.power(
                        word, span % motif_length, span.bit_length() - 1
                    )
                    pointed = rotate_ring(target, phase)
                    turns, tail = divmod(run_length - span, len(pointed))
                    middle_root = arena.repeat(arena.word(pointed), turns)
                    if tail:
                        middle_root = arena.concat(
                            middle_root, arena.word(pointed[:tail])
                        )
                    cyclic_power.local_cells += (
                        span * (left_len + right_len) + span * (span + 1) // 2
                    )
                    return arena.concat_many(
                        (arena.word(left_out), middle_root, arena.word(right_out))
                    )
                finally:
                    scratch.release(charge, charge)
    # Keep the existing packed incumbent for short non-admitted inputs.
    if blocks <= 32:
        return None
    # Preserve the cheaper existing aligned large-unit compiler.
    if (
        arena.nodes[root].kind == "REPEAT"
        and motif_length > 32
        and motif_length % span == 0
        and motif_length // span <= 256
    ):
        return None
    # Blocks [first,last) lie entirely inside the certified repeated
    # interval. Partial blocks at its ends belong to the finite fringes.
    first = (offset + span - 1) // span
    last = (offset + run_length) // span
    period = motif_length // gcd(motif_length, span)
    run_blocks = last - first
    prefix_blocks = first
    suffix_blocks = blocks - last
    ring_available = cyclic_power is not None and motif_length <= 32
    if (
        (not ring_available and period > 32)
        or run_blocks < 2 * period
        or prefix_blocks > 8
        or suffix_blocks > 8
    ):
        return None

    charge = 4 * (period + prefix_blocks + suffix_blocks) + 16
    if ring_available:
        charge += 4 * motif_length
    if not scratch.try_acquire(charge, charge):
        return None
    try:
        word = (
            tuple(symbol_at(arena, motif, i) for i in range(motif_length))
            if ring_available
            else ()
        )
        if ring_available and any(type(x) is not int or not 0 <= x < 100 for x in word):
            raise ValueError("H periodic source contains a non-base-100 cell")
        if ring_available and ring_tiles is not None and cyclic_power is not None:
            # Recursive proof tags only pay on a certified rotation return.
            # Long-orbit rings still use the direct interior quotient, with
            # the original cheaper exact-content boundary kernel.
            ring_tiles.enabled = cyclic_power.is_rotor(word)
        zero = 0
        if ring_available and ring_tiles is not None:
            zero = ring_tiles.tile((0,), 0, span.bit_length() - 1)
        else:
            for _ in range(span.bit_length() - 1):
                zero = pair(zero, zero)

        def interval(node: int, begin: int, end: int) -> int:
            # A CONCAT contributes at most two tasks and a REPEAT at most
            # three. Each descent advances through an acyclic source node.
            frames = 3 * len(arena.nodes)
            scratch.acquire(frames, frames)
            try:
                return fold_slp_interval(
                    arena,
                    node,
                    begin,
                    end,
                    identity=arena.empty_id,
                    length=lambda item: arena.nodes[item].length,
                    full_value=lambda item, _reverse: item,
                    compose=arena.concat,
                    repeat=arena.repeat,
                )
            finally:
                scratch.release(frames, frames)

        def block(index: int) -> int:
            begin = index * span
            section = interval(root, begin, min(cells, begin + span))
            short = span - arena.nodes[section].length
            if short:
                section = arena.concat(section, arena.repeat(arena.terminal(0), short))
            return tile_from_slp(arena, section)

        def edge(previous: int, current: int) -> int:
            return publish(arena, middle(pair(previous, current)))

        outputs: list[int] = []
        previous = zero
        for index in range(first):
            current = block(index)
            outputs.append(edge(previous, current))
            previous = current

        if ring_available and cyclic_power is not None:
            # The output at i depends on [i-span,i]. Only the first full
            # block touches the left seam. The complete remaining interior
            # is one exact powered ring, not a collection of rotated cones.
            target, phase = cyclic_power.power(
                word, (first + 1) * span - offset, span.bit_length() - 1
            )
            pointed = rotate_ring(target, phase)
            turns, tail = divmod((run_blocks - 1) * span, len(pointed))
            first_tile = (
                block(first)
                if ring_tiles is None
                else ring_tiles.tile(word, first * span - offset, span.bit_length() - 1)
            )
            outputs.append(edge(previous, first_tile))
            outputs.append(arena.repeat(arena.word(pointed), turns))
            if tail:
                outputs.append(arena.word(pointed[:tail]))
            previous = (
                block(last - 1)
                if ring_tiles is None
                else ring_tiles.tile(
                    word, (last - 1) * span - offset, span.bit_length() - 1
                )
            )
        else:
            # Large motifs retain the older finite block-phase quotient.
            phases = [block(first + i) for i in range(period)]
            outputs.append(edge(previous, phases[0]))
            ring = [edge(phases[i], phases[(i + 1) % period]) for i in range(period)]
            internal = run_blocks - 1
            turns, tail = divmod(internal, period)
            if turns:
                outputs.append(arena.repeat(arena.concat_many(ring), turns))
            if tail:
                outputs.append(arena.concat_many(ring[:tail]))
            previous = phases[(run_blocks - 1) % period]
        for index in range(last, blocks):
            current = block(index)
            outputs.append(edge(previous, current))
            previous = current
        outputs.append(edge(previous, zero))
        result = arena.concat_many(outputs)
        # The final physical block may have been padded. The true H row
        # contains exactly one extra span, regardless of that padding.
        if cells % span:
            result = interval(result, 0, cells + span)
        return result
    finally:
        scratch.release(charge, charge)
