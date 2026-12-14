"""Bounded optional kernels. The receiving sequence owner issues the output."""

from __future__ import annotations

import os
import platform
import sys
from collections.abc import Callable
from contextlib import ExitStack
from dataclasses import dataclass
from functools import cache
from importlib import import_module
from typing import TYPE_CHECKING, Protocol, TypeVar, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.metric_keys import native_reverse as _keys

if TYPE_CHECKING:
    from number_compiler.resources.ledger import ResourceLedger

_T = TypeVar("_T")
_MODULE = "number_compiler.kernels._reverse_quotients"
_TABLE_CAP = 4 * 1024 * 1024
# Folded width receipts use the fixed height-two table; its checked peak is
# 290,128 bytes. The separate joint bank shares the remaining admission cap.
_FOLDED_WIDTH_TABLE_CAP = 300_000
_SCRATCH_CAP = 64 * 1024 * 1024
_MAX_GUARD_NODES = 8192


@dataclass(frozen=True, slots=True)
class DiagonalWork:
    tiles: int
    fringe_gates: int
    rows: int
    word_updates: int
    table_entries: int
    table_bytes: int
    setup_ms: float
    evaluation_ms: float


@dataclass(frozen=True, slots=True)
class PairWork:
    states: int
    bands: int
    joins: int
    pulls: int
    births: int
    table_bytes: int
    hinge_cells: int = 0
    joint_bands: int = 0
    joint_columns: int = 0
    joint_probes: int = 0
    joint_collar_cells: int = 0
    joint_clock_13: int = 0
    joint_clock_7: int = 0
    joint_clock_two_births: int = 0
    joint_clock_one_birth: int = 0
    join_bank_probes: int = 0
    join_bank_builds: int = 0
    join_bank_row_compares: int = 0
    join_bank_slots: int = 0
    tile_attempts: int = 0
    tile_actions: int = 0
    tile_cores: int = 0
    tile_refusals: int = 0
    tile_converted_pairs: int = 0
    tile_peak_bytes: int = 0
    tile_edge_clocks: int = 0
    frontier_probes: int = 0
    frontier_steps: int = 0
    frontier_hits: int = 0
    frontier_joins: int = 0
    frontier_leaves: int = 0
    frontier_skipped_columns: int = 0
    frontier_nodes: int = 0
    frontier_admission_columns: int = 0
    frontier_peak_bytes: int = 0
    frontier_reclaims: int = 0
    tile_macro_spans: int = 0
    tile_macro_cores: int = 0
    tile_macro_source_words: int = 0
    frontier_marker_runs: int = 0
    tile_marker_spans: int = 0
    tile_marker_cores: int = 0


class _Kernels(Protocol):
    def multiply(
        self, source: str, multiplier: int, steps: int, side: int
    ) -> tuple[str, tuple[int, int, int, int, int, int, float, float]]: ...

    def add(
        self, source: bytes, steps: int, height: int, width: int, max_bytes: int
    ) -> tuple[bytes, tuple[int, int, int, int, int, int]]: ...

    def add_folded(
        self, half: bytes, center: int, steps: int, max_bytes: int
    ) -> tuple[bytes, int, tuple[int, ...]]: ...

    def guard98(
        self, interior: bytes, returns: int, endpoint: bool, node_cap: int
    ) -> tuple[int, int, int]: ...

    def add_laurent(
        self, source: str, steps: int
    ) -> tuple[tuple[int, int, int, int, int, int], int, int]: ...


@cache
def _load() -> _Kernels | None:
    try:
        return cast(
            _Kernels, import_module("number_compiler.kernels._reverse_quotients")
        )
    except ModuleNotFoundError as error:
        if error.name != _MODULE:
            raise
        return None


def _reserve(stack: ExitStack, ledger: ResourceLedger, owner: int, slots: int) -> bool:
    try:
        stack.enter_context(ledger.reservation(owner, nodes=slots, entries=slots))
    except BlockContextBudgetExceeded:
        return False
    return True


def _decimal(value: int) -> str:
    try:
        return str(value)
    except ValueError:
        digits = bytes(digit + 48 for digit in iter_digits_lsd(value, 10))
        return digits[::-1].decode("ascii")


def native_laurent_projection(
    ledger: ResourceLedger, source: int, steps: int
) -> tuple[tuple[int, int, int, int, int, int], int, int] | None:
    """The receiving owner reserves the spatial band and commits its projection."""
    if not 512 <= steps <= 16_384 or not source:
        return None
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        return None
    option = os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE")
    # Default admission covers the measured checkpoint and source widths.
    # The explicit native override retains the larger bounded evaluator.
    if option != "1" and (
        option is not None
        or sys.platform != "darwin"
        or platform.machine().lower() not in {"arm64", "aarch64"}
        or steps != 512
        or source.bit_length() > 14_280
    ):
        return None
    native = _load()
    if native is None or not hasattr(native, "add_laurent"):
        return None
    return native.add_laurent(_decimal(source), steps)


_NATIVE_MACRO_KEYS = (
    _keys.NATIVE_MACRO_HITS,
    _keys.NATIVE_MACRO_JOINS,
    _keys.NATIVE_MACRO_LEAVES,
    _keys.NATIVE_MACRO_SKIPPED,
    _keys.NATIVE_MACRO_NODES,
    _keys.NATIVE_MACRO_ACTIONS,
    _keys.NATIVE_MACRO_BANDS,
    _keys.NATIVE_MACRO_REFUSALS,
    _keys.NATIVE_MACRO_BYTES,
    _keys.NATIVE_MACRO_RECLAIMS,
    _keys.NATIVE_MACRO_HIT_WORDS,
    _keys.NATIVE_CARTIER_STATES,
    _keys.NATIVE_CARTIER_CELLS,
    _keys.NATIVE_CARTIER_REGIONS,
    _keys.NATIVE_CARTIER_DIGITS,
    _keys.NATIVE_CARTIER_PORT_BUILDS,
    _keys.NATIVE_CARTIER_BAND_WORDS,
)


_NATIVE_MACRO_EXTRA_KEYS = (
    _keys.NATIVE_MACRO_COMMITTED_BLOCKS,
    _keys.NATIVE_MACRO_RESUMED_BLOCKS,
    _keys.NATIVE_MACRO_NUMERIC_MATERIALIZATIONS,
    _keys.NATIVE_MACRO_TEXT_PUBLICATIONS,
)


_NATIVE_SPATIAL_KEYS = (
    _keys.NATIVE_SPATIAL_ROOTS,
    _keys.NATIVE_SPATIAL_ROOT_HITS,
    _keys.NATIVE_SPATIAL_HITS,
    _keys.NATIVE_SPATIAL_JOINS,
    _keys.NATIVE_SPATIAL_LEAVES,
    _keys.NATIVE_SPATIAL_OWNERS,
    _keys.NATIVE_SPATIAL_ALIASES,
    _keys.NATIVE_SPATIAL_REFUSALS,
    _keys.NATIVE_SPATIAL_BYTES,
)
_NATIVE_MACRO_LENGTHS = (17, 21, 21 + len(_NATIVE_SPATIAL_KEYS))


def rev10_scratch_slots(width: int, steps: int, side: int) -> int:
    """Reserve the whole native call, including donor/receiver and checkpoint.

    The native flat memo allocates by capacity, not occupied entries. Keep
    the same conservative upper bound as Bank, plus the Cartier source
    plan, packed suffix states and caller/source-publication buffers. This
    is a pre-call reservation, not a post-hoc measurement of RSS.
    """
    extent = width + steps
    if side > 4:
        if (
            width < 512
            and os.environ.get("NUMBER_COMPILER_ENABLE_REV10_SPATIAL") != "1"
        ):
            return 256 * (extent + 256)
        # Exact alias capacity, owner arena, fixed small-leaf atlas and
        # source/Cartier/frontier buffers. Native caps cannot be raised by
        # an environment override. No 10**side parent table is allocated.
        capacity = min(32768, 64 + 8 * extent)
        slots = 128 * capacity + 1048576 + 256 * (extent + 256)
    else:
        slots = 128 * 10**side + 256 * (extent + 256)
    if (
        side <= 4
        and os.environ.get("NUMBER_COMPILER_ENABLE_REV10_DENSE") == "1"
        and os.environ.get("NUMBER_COMPILER_REV10_MACRO", "1") == "1"
    ):
        nodes = min(16384, extent // 4 + 64)
        actions = min(8192, extent // 8 + 32)
        # Normal capacity bounds also cover an explicitly smaller memo.
        bank = 2 * (128 * (nodes + 1) + 512 * actions + 16384)
        bank += 8 * extent + 4 * (nodes + 1)
        plan = 262144 + 8 * extent
        packed = 160 * ((steps // 4 + 63) // 64)
        slots = max(slots, bank + plan + packed + 16 * (extent + 256) + 65536)
    return slots


def record_macro_work(
    ledger: ResourceLedger,
    counts: tuple[int, ...],
    slots: int,
    *,
    steps: int | None = None,
    word_updates: int | None = None,
) -> None:
    """Account for the native action bank only after validating its receipt."""
    if (
        type(counts) is not tuple
        or len(counts) not in _NATIVE_MACRO_LENGTHS
        or any(type(value) is not int or value < 0 for value in counts)
    ):
        raise RuntimeError("invalid native macro work receipt")
    (
        hits,
        joins,
        leaves,
        skipped,
        _nodes,
        actions,
        _bands,
        refusals,
        size,
        _reclaims,
        hit_words,
    ) = counts[:11]
    states, cells, regions, digits, ports, band_words = counts[11:17]
    extra = counts[17:21]
    spatial = counts[21:]
    if extra:
        committed, resumed, materializations, publications = extra
        if (
            (committed or resumed)
            and steps is not None
            and committed + resumed != steps // 4
        ):
            raise RuntimeError("invalid native macro handoff receipt")
        if publications > materializations:
            raise RuntimeError("invalid native macro publication receipt")
    if spatial:
        (
            roots,
            root_hits,
            spatial_hits,
            spatial_joins,
            spatial_leaves,
            owners,
            aliases,
            spatial_refusals,
            spatial_bytes,
        ) = spatial
        if (
            (roots and word_updates)
            or root_hits > roots
            or root_hits > spatial_hits
            or roots > spatial_hits + spatial_joins
            or spatial_leaves > 4 * spatial_joins
            or owners + spatial_refusals != spatial_joins
            or aliases < 4 * owners
            or aliases > 32 * owners
            or aliases > 32768
            or spatial_bytes + size > slots
            or (not spatial_bytes and any(spatial))
        ):
            raise RuntimeError("invalid native spatial action receipt")
    if (
        size > slots
        or hit_words > skipped
        or hits > hit_words
        or actions > joins + leaves + ports
        or refusals > 1
        or (not size and any(counts[:21]))
        or states > 8 * 64
        # One long stationary station graph (pitch at most 259) can
        # coexist with the ordinary short graphs in this native call.
        or not states <= cells <= 32 * states
        or regions > 8
        or bool(regions) != bool(digits)
        or (regions and (not states or digits < 256 * regions or not band_words))
        or (ports and not states)
    ):
        raise RuntimeError("invalid native macro action accounting")
    for key, value in zip(_NATIVE_MACRO_KEYS, counts[:17], strict=True):
        if value:
            ledger.bump(key, value)
    for key, value in zip(_NATIVE_MACRO_EXTRA_KEYS, extra, strict=False):
        if value:
            ledger.bump(key, value)
    for key, value in zip(_NATIVE_SPATIAL_KEYS, spatial, strict=False):
        if value:
            ledger.bump(key, value)


def diagonal_endpoint(
    ledger: ResourceLedger,
    scratch_owner: int,
    value: int,
    multiplier: int,
    steps: int,
    max_state_bits: int,
    receive: Callable[[str, DiagonalWork], _T],
    *,
    tile_side: int | None = None,
) -> _T | None:
    """Apply a bounded diagonal and give its result to the charged receiver."""
    if tile_side is not None and (
        type(tile_side) is not int or tile_side not in (3, 4, 5, 6, 7)
    ):
        raise ValueError("tile side must be 3..7")
    if multiplier not in (2, 5) or value < 0:
        raise ValueError("invalid reflected diagonal source")
    minimum_steps = 128 if multiplier == 5 else 512
    if multiplier == 5 and value.bit_length() <= 512:
        minimum_steps = 64
    if multiplier == 2 and value.bit_length() >= 425:
        minimum_steps = 256
    if not minimum_steps <= steps <= 1_000_000 or value == 0:
        return None
    bits = value.bit_length()
    width = (bits * 30103 + 99999) // 100000
    if width > 32 * steps or (3322 * (width + steps) + 999) // 1000 > max_state_bits:
        return None
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        return None
    native = _load()
    if native is None:
        return None

    side = tile_side if tile_side is not None else (3 if steps < 8192 else 4)
    slots = rev10_scratch_slots(width, steps, side)
    if slots > _SCRATCH_CAP:
        return None
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        front = getattr(native, "multiply_front_profiled", None)
        macro: (
            Callable[
                [str, int, int, int],
                tuple[
                    str,
                    tuple[int, int, int, int, int, int, float, float],
                    tuple[int, ...],
                ],
            ]
            | None
        ) = getattr(native, "multiply_macro_profiled", None)
        macro_counts: tuple[int, ...] | None = None
        front_columns = 0
        front_probes = 0
        train_columns = 0
        train_words_skipped = 0
        train_ready_lookups = 0
        if (
            side <= 4
            and os.environ.get("NUMBER_COMPILER_ENABLE_REV10_FRONT") == "1"
            and callable(front)
        ):
            typed_front = cast(
                Callable[
                    [str, int, int, int],
                    tuple[
                        str,
                        tuple[int, int, int, int, int, int, float, float],
                        int,
                        int,
                        int,
                        int,
                        int,
                    ],
                ],
                front,
            )
            (
                digits,
                counters,
                front_columns,
                front_probes,
                train_columns,
                train_words_skipped,
                train_ready_lookups,
            ) = typed_front(_decimal(value), multiplier, steps, side)
            if (
                type(front_columns) is not int
                or front_columns < 0
                or type(front_probes) is not int
                or front_probes < 0
                or type(train_columns) is not int
                or train_columns < 0
                or type(train_words_skipped) is not int
                or train_words_skipped < 0
                or type(train_ready_lookups) is not int
                or train_ready_lookups < 0
            ):
                raise RuntimeError("invalid native periodic front work")
        elif callable(macro):
            digits, counters, macro_counts = macro(
                _decimal(value), multiplier, steps, side
            )
        else:
            digits, counters = native.multiply(_decimal(value), multiplier, steps, side)
        work = DiagonalWork(*counters)
        if (
            not digits
            or not digits.isascii()
            or not digits.isdecimal()
            or (len(digits) > 1 and digits[0] == "0")
            or len(digits) > width + steps
            or work.rows
            or type(work.word_updates) is not int
            or work.word_updates < 0
            or (
                os.environ.get("NUMBER_COMPILER_ENABLE_REV10_DENSE") != "1"
                and work.word_updates != 0
            )
            or train_columns > front_columns
            or train_ready_lookups > width + steps
            or front_probes > width + steps
            or work.table_bytes > slots
        ):
            raise RuntimeError("invalid native diagonal endpoint")
        if macro_counts is not None:
            record_macro_work(
                ledger, macro_counts, slots, steps=steps, word_updates=work.word_updates
            )
        if train_columns:
            ledger.bump(_keys.NATIVE_DENSE_TRAIN_COLUMNS, train_columns)
        if train_words_skipped:
            ledger.bump(_keys.NATIVE_DENSE_TRAIN_SKIPPED_WORDS, train_words_skipped)
        if train_ready_lookups:
            ledger.bump(_keys.NATIVE_DENSE_TRAIN_READY_LOOKUPS, train_ready_lookups)
        if front_probes:
            ledger.bump(_keys.NATIVE_DENSE_FRONT_PROBES, front_probes)
        if front_columns:
            ledger.bump(_keys.NATIVE_DENSE_FRONT_COLUMNS, front_columns)
        if work.word_updates:
            ledger.bump(_keys.NATIVE_DENSE_ENDPOINTS)
            ledger.bump(_keys.NATIVE_DENSE_WORD_UPDATES, work.word_updates)
        ledger.bump(_keys.NATIVE_DIAGONAL_TILES, work.tiles)
        ledger.bump(_keys.NATIVE_DIAGONAL_FRINGE_GATES, work.fringe_gates)
        ledger.bump(_keys.NATIVE_DIAGONAL_TABLE_ENTRIES, work.table_entries)
        ledger.bump(_keys.NATIVE_DIAGONAL_TABLE_BYTES, work.table_bytes)
        return receive(digits, work)


@dataclass(frozen=True, slots=True)
class GuardedCartierReadout:
    """One source-bound joint mark; times count paired transitions from 1."""

    digit: int
    left: int
    right: int
    emitted: int
    first_possible: int | None
    first_unavoidable: int | None
    classes: int
    order: int


def guarded_cartier_band(
    ledger: ResourceLedger,
    scratch_owner: int,
    value: int,
    multiplier: int,
    pairs: int,
    raw_point: int,
    allowed: bytes,
) -> GuardedCartierReadout | None:
    """Read the existing native Cartier plan, not a second physical walker.

    raw_point is in the reversed zero-trimmed source chart. A byte at
    (digit*m*m+left)*m*m+right guards the whole joint mark. A refused source
    or missing dependency cone issues no readout. Zero hit means no failure
    within the admitted horizon. This concrete-source receiver is not an
    arbitrary branching exterior grammar issuer.
    """
    if (
        type(multiplier) is not int
        or multiplier not in (2, 5)
        or type(value) is not int
        or value < 1
        or type(pairs) is not int
        or pairs < 0
        or type(raw_point) is not int
        or raw_point < 0
        or type(allowed) is not bytes
        or len(allowed) != 10 * multiplier**4
        or any(bit not in (0, 1) for bit in allowed)
    ):
        raise ValueError("invalid guarded Cartier demand")
    width = (value.bit_length() * 30103 + 99999) // 100000
    if width > 262144 or raw_point >= width or 2 * pairs + 3 > width:
        return None
    native = _load()
    receiver = getattr(native, "guarded_cartier_band", None)
    if not callable(receiver):
        return None
    slots = 262144 + 8 * width
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        typed = cast(
            Callable[[str, int, int, int, bytes], tuple[int, ...] | None],
            receiver,
        )
        result = typed(_decimal(value), multiplier, pairs, raw_point, allowed)
        if result is None:
            return None
        if len(result) != 11 or any(type(x) is not int or x < 0 for x in result):
            raise RuntimeError("invalid guarded Cartier receipt")
        (
            d,
            p,
            q,
            emitted,
            possible,
            unavoidable,
            classes,
            order,
            states,
            cells,
            size,
        ) = result
        total = multiplier**2 * d + multiplier * (q % multiplier) + p // multiplier
        if (
            d >= 10
            or emitted >= 10
            or p >= multiplier**2
            or q >= multiplier**2
            or divmod(total, 10)
            != (multiplier * (p % multiplier) + q // multiplier, emitted)
            or not 0 <= possible == unavoidable <= pairs
            or not 1 <= classes <= 64
            or not classes <= order <= 2048
            or not classes <= states <= 512
            or not states <= cells <= 32 * states + 227
            or not 0 < size <= slots
        ):
            raise RuntimeError("invalid guarded Cartier response")
        ledger.bump(_keys.NATIVE_CARTIER_STATES, states)
        ledger.bump(_keys.NATIVE_CARTIER_CELLS, cells)
        ledger.bump(_keys.NATIVE_MACRO_BYTES, size)
        return GuardedCartierReadout(
            d, p, q, emitted, possible or None, unavoidable or None, classes, order
        )


def _pair_admission(
    ledger: ResourceLedger, width: int, steps: int, *, table_cap: int = _TABLE_CAP
) -> tuple[_Kernels, int] | None:
    if not 512 <= steps <= 65536 or width <= 0:
        return None
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        return None
    slots = table_cap + 128 * (width + steps + 16)
    if slots > _SCRATCH_CAP:
        return None
    native = _load()
    return None if native is None else (native, slots)


def native_folded_width_action(
    ledger: ResourceLedger,
    scratch_owner: int,
    source_width: int,
    source: Callable[[], tuple[bytes, int | None]],
    steps: int,
) -> tuple[bytes, int | None, int] | None:
    """Receive an exact folded endpoint and its chronological width work."""
    if os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE") != "1":
        return None
    admitted = _pair_admission(
        ledger, source_width, steps, table_cap=_FOLDED_WIDTH_TABLE_CAP
    )
    if admitted is None:
        return None
    native, slots = admitted
    name = (
        "add_folded_joint4_width"
        if os.environ.get("NUMBER_COMPILER_ENABLE_Q19_JOINT4") == "1"
        else "add_folded_width"
    )
    method = getattr(native, name, None)
    if not callable(method):
        return None
    receive = cast(Callable[[bytes, int, int, int], tuple[bytes, int, int]], method)
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        half, center = source()
        if 2 * len(half) + (center is not None) != source_width:
            raise ValueError("native folded source width changed during admission")
        try:
            pairs, raw_center, visits = receive(
                half, -1 if center is None else center, steps, _FOLDED_WIDTH_TABLE_CAP
            )
        except ValueError as error:
            if str(error) == "causal quotient table budget exceeded":
                return None
            raise
        if (
            type(pairs) is not bytes
            or type(raw_center) is not int
            or type(visits) is not int
        ):
            raise RuntimeError("invalid native folded width receipt")
        width = 2 * len(pairs) + (raw_center >= 0)
        if (
            not -1 <= raw_center <= 9
            or not source_width <= width <= source_width + steps
            or not steps * source_width <= visits <= steps * (source_width + steps - 1)
            or (pairs and (pairs[0] == 0 or max(pairs) > 18))
            or (not pairs and raw_center < 0)
        ):
            raise RuntimeError("invalid native folded width receipt")
        return pairs, None if raw_center < 0 else raw_center, visits


def _record_pair_work(ledger: ResourceLedger, work: PairWork) -> None:
    ledger.bump(_keys.NATIVE_PAIR_STATES, work.states)
    ledger.bump(_keys.NATIVE_PAIR_BIRTHS, work.births)
    ledger.bump(_keys.NATIVE_PAIR_BANDS, work.bands)
    ledger.bump(_keys.NATIVE_PAIR_JOINS, work.joins)
    ledger.bump(_keys.NATIVE_PAIR_PULLS, work.pulls)
    previous_table_peak = ledger.counters.get(_keys.NATIVE_PAIR_TABLE_PEAK_BYTES, 0)
    if work.table_bytes > previous_table_peak:
        ledger.bump(
            _keys.NATIVE_PAIR_TABLE_PEAK_BYTES, work.table_bytes - previous_table_peak
        )
    if work.tile_attempts:
        ledger.bump(_keys.NATIVE_PAIR_TILE_ATTEMPTS, work.tile_attempts)
        ledger.bump(_keys.NATIVE_PAIR_TILE_ACTIONS, work.tile_actions)
        if work.tile_edge_clocks:
            ledger.bump(_keys.NATIVE_PAIR_TILE_EDGE_CLOCKS, work.tile_edge_clocks)
        ledger.bump(_keys.NATIVE_PAIR_TILE_CORES, work.tile_cores)
        ledger.bump(_keys.NATIVE_PAIR_TILE_REFUSALS, work.tile_refusals)
        ledger.bump(_keys.NATIVE_PAIR_TILE_CONVERTED_PAIRS, work.tile_converted_pairs)
        previous_peak = ledger.counters.get(_keys.NATIVE_PAIR_TILE_PEAK_BYTES, 0)
        if work.tile_peak_bytes > previous_peak:
            ledger.bump(
                _keys.NATIVE_PAIR_TILE_PEAK_BYTES, work.tile_peak_bytes - previous_peak
            )
    if work.tile_macro_spans:
        ledger.bump(_keys.NATIVE_PAIR_TILE_MACRO_SPANS, work.tile_macro_spans)
        ledger.bump(_keys.NATIVE_PAIR_TILE_MACRO_CORES, work.tile_macro_cores)
        ledger.bump(
            _keys.NATIVE_PAIR_TILE_MACRO_SOURCE_WORDS, work.tile_macro_source_words
        )
    if work.tile_marker_spans:
        ledger.bump(_keys.NATIVE_PAIR_TILE_MARKER_SPANS, work.tile_marker_spans)
        ledger.bump(_keys.NATIVE_PAIR_TILE_MARKER_CORES, work.tile_marker_cores)
    if work.frontier_probes:
        for key, value in (
            (_keys.NATIVE_PAIR_FRONTIER_PROBES, work.frontier_probes),
            (_keys.NATIVE_PAIR_FRONTIER_STEPS, work.frontier_steps),
            (_keys.NATIVE_PAIR_FRONTIER_HITS, work.frontier_hits),
            (_keys.NATIVE_PAIR_FRONTIER_JOINS, work.frontier_joins),
            (_keys.NATIVE_PAIR_FRONTIER_LEAVES, work.frontier_leaves),
            (_keys.NATIVE_PAIR_FRONTIER_SKIPPED_COLUMNS, work.frontier_skipped_columns),
            (_keys.NATIVE_PAIR_FRONTIER_NODES, work.frontier_nodes),
            (
                _keys.NATIVE_PAIR_FRONTIER_ADMISSION_COLUMNS,
                work.frontier_admission_columns,
            ),
            (_keys.NATIVE_PAIR_FRONTIER_RECLAIMS, work.frontier_reclaims),
            (_keys.NATIVE_PAIR_FRONTIER_MARKER_RUNS, work.frontier_marker_runs),
        ):
            ledger.bump(key, value)
        previous_peak = ledger.counters.get(_keys.NATIVE_PAIR_FRONTIER_PEAK_BYTES, 0)
        if work.frontier_peak_bytes > previous_peak:
            ledger.bump(
                _keys.NATIVE_PAIR_FRONTIER_PEAK_BYTES,
                work.frontier_peak_bytes - previous_peak,
            )
    if work.join_bank_probes or work.join_bank_row_compares:
        ledger.bump(_keys.NATIVE_PAIR_BANK_PROBES, work.join_bank_probes)
        ledger.bump(_keys.NATIVE_PAIR_BANK_BUILDS, work.join_bank_builds)
        ledger.bump(_keys.NATIVE_PAIR_BANK_ROW_COMPARES, work.join_bank_row_compares)
        ledger.bump(_keys.NATIVE_PAIR_BANK_SLOTS, work.join_bank_slots)
    if work.hinge_cells:
        ledger.bump(_keys.NATIVE_PAIR_HINGE_CELLS, work.hinge_cells)
    if work.joint_bands or work.joint_probes:
        ledger.bump(_keys.NATIVE_PAIR_JOINT_BANDS, work.joint_bands)
        ledger.bump(_keys.NATIVE_PAIR_JOINT_COLUMNS, work.joint_columns)
        ledger.bump(_keys.NATIVE_PAIR_JOINT_PROBES, work.joint_probes)
        ledger.bump(_keys.NATIVE_PAIR_JOINT_COLLAR_CELLS, work.joint_collar_cells)
        ledger.bump(_keys.NATIVE_PAIR_JOINT_CLOCK_13, work.joint_clock_13)
        ledger.bump(_keys.NATIVE_PAIR_JOINT_CLOCK_7, work.joint_clock_7)
        if work.joint_clock_one_birth:
            ledger.bump(
                _keys.NATIVE_PAIR_JOINT_CLOCK_ONE_BIRTH, work.joint_clock_one_birth
            )
        if work.joint_clock_two_births:
            ledger.bump(
                _keys.NATIVE_PAIR_JOINT_CLOCK_TWO_BIRTHS, work.joint_clock_two_births
            )


def native_pair_action(
    ledger: ResourceLedger,
    scratch_owner: int,
    source_pairs: bytes | Callable[[], bytes],
    steps: int,
    receive: Callable[[bytes, PairWork], _T],
    *,
    source_width: int | None = None,
) -> _T | None:
    """Run the finite causal kernel, keeping the exact pairs charged until use."""
    width = len(source_pairs) if isinstance(source_pairs, bytes) else source_width
    if width is None:
        raise ValueError("deferred Q19 pairs require an authenticated width")
    admitted = _pair_admission(ledger, width, steps)
    if admitted is None:
        return None
    native, slots = admitted
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        payload = source_pairs() if callable(source_pairs) else source_pairs
        if len(payload) != width:
            raise ValueError("native Q19 source width changed during admission")
        pairs, counters = native.add(
            payload, steps, 2, 2 if steps >= 32768 else 1, _TABLE_CAP
        )
        work = PairWork(*counters)
        if (
            not pairs
            or not 0 <= work.births <= steps
            or len(pairs) != width + work.births
            or pairs != pairs[::-1]
            or max(pairs) > 18
            or work.table_bytes > _TABLE_CAP
        ):
            raise RuntimeError("invalid native causal endpoint")
        _record_pair_work(ledger, work)
        return receive(pairs, work)


def native_folded_pair_action(
    ledger: ResourceLedger,
    scratch_owner: int,
    source_half: Callable[[], bytes],
    center: int | None,
    steps: int,
    receive: Callable[[bytes, int | None, PairWork], _T],
    *,
    source_width: int,
) -> _T | None:
    """Run an authenticated half-field and return its exact center and half."""
    admitted = _pair_admission(ledger, source_width, steps)
    if admitted is None:
        return None
    native, slots = admitted
    if not callable(getattr(native, "add_folded", None)):
        return None
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        half = source_half()
        if 2 * len(half) + (center is not None) != source_width:
            raise ValueError("native Q19 source width changed during admission")
        joint = getattr(native, "add_folded_joint4", None)
        if os.environ.get("NUMBER_COMPILER_ENABLE_Q19_JOINT4") == "1" and callable(
            joint
        ):
            apply_joint = cast(
                Callable[[bytes, int, int, int], tuple[bytes, int, tuple[int, ...]]],
                joint,
            )
            pairs, raw_center, counters = apply_joint(
                half, -1 if center is None else center, steps, _TABLE_CAP
            )
        else:
            pairs, raw_center, counters = native.add_folded(
                half, -1 if center is None else center, steps, _TABLE_CAP
            )
        work = PairWork(*counters)
        joint_births = (
            3 * (work.joint_clock_13 + work.joint_clock_7)
            + (2 * work.joint_clock_two_births)
            + work.joint_clock_one_birth
        )
        if (
            not -1 <= raw_center <= 9
            or not 0 <= work.births <= steps
            or 2 * len(pairs) + (raw_center >= 0) != source_width + work.births
            or (pairs and (not 0 < pairs[0] <= 18 or max(pairs) > 18))
            or (not pairs and raw_center < 0)
            or work.table_bytes > _TABLE_CAP
            or min(
                work.join_bank_probes,
                work.join_bank_builds,
                work.join_bank_row_compares,
                work.join_bank_slots,
            )
            < 0
            or work.join_bank_builds > work.join_bank_probes
            or work.join_bank_builds > work.join_bank_slots
            or 2 * work.join_bank_probes > work.joins
            or work.join_bank_slots > _TABLE_CAP // 4
            or (work.join_bank_slots == 0 and work.join_bank_probes != 0)
            or min(
                work.tile_attempts,
                work.tile_actions,
                work.tile_cores,
                work.tile_refusals,
                work.tile_converted_pairs,
                work.tile_peak_bytes,
            )
            < 0
            or min(
                work.frontier_probes,
                work.frontier_steps,
                work.frontier_hits,
                work.frontier_joins,
                work.frontier_leaves,
                work.frontier_skipped_columns,
                work.frontier_nodes,
                work.frontier_admission_columns,
                work.frontier_peak_bytes,
                work.frontier_reclaims,
            )
            < 0
            or not 0 <= work.frontier_marker_runs <= work.frontier_joins
            or not 0 <= work.tile_marker_spans <= work.tile_macro_spans
            or not work.tile_marker_spans
            <= work.tile_marker_cores
            <= work.tile_macro_cores
            or (not work.tile_marker_spans and work.tile_marker_cores != 0)
            or work.frontier_peak_bytes > work.table_bytes
            or work.frontier_steps > steps
            or (
                work.frontier_probes == 0
                and any(
                    (
                        work.frontier_steps,
                        work.frontier_hits,
                        work.frontier_nodes,
                        work.frontier_leaves,
                        work.frontier_joins,
                        work.frontier_skipped_columns,
                        work.frontier_admission_columns,
                        work.frontier_peak_bytes,
                        work.frontier_reclaims,
                    )
                )
            )
            or work.frontier_hits > work.frontier_skipped_columns
            or work.frontier_steps + 4 * (work.tile_actions + work.joint_bands) > steps
            or work.frontier_steps + work.tile_actions + work.joint_bands > work.bands
            or work.tile_actions + work.tile_refusals != work.tile_attempts
            or not 0 <= work.tile_edge_clocks <= work.tile_attempts
            or min(
                work.tile_macro_spans,
                work.tile_macro_cores,
                work.tile_macro_source_words,
            )
            < 0
            or work.tile_macro_spans > work.tile_macro_cores
            or (
                not work.tile_macro_spans
                and (work.tile_macro_cores or work.tile_macro_source_words)
            )
            or (work.tile_macro_spans and not work.tile_attempts)
            or work.tile_cores + work.tile_macro_cores < work.tile_actions
            or 4 * (work.tile_actions + work.joint_bands) > steps
            or work.tile_actions + work.joint_bands > work.bands
            or work.tile_peak_bytes > slots - _TABLE_CAP
            or 4 * work.joint_bands > steps
            or not 0 <= work.joint_bands <= work.bands
            or min(
                work.joint_clock_13,
                work.joint_clock_7,
                work.joint_clock_two_births,
                work.joint_clock_one_birth,
            )
            < 0
            or not 0 <= work.births - joint_births <= steps - 4 * work.joint_bands
            or work.joint_probes < 0
            or work.joint_collar_cells < 0
            or work.joint_columns < 48 * work.joint_bands
            or work.joint_clock_13
            + work.joint_clock_7
            + work.joint_clock_two_births
            + work.joint_clock_one_birth
            != work.joint_bands
        ):
            raise RuntimeError("invalid native folded causal endpoint")
        _record_pair_work(ledger, work)
        return receive(pairs, None if raw_center < 0 else raw_center, work)


@dataclass(frozen=True, slots=True)
class GuardProjection:
    """Conditional border response before binding to the physical source."""

    mask: int
    nodes: int
    appends: int
    endpoint: bool

    @property
    def admitted(self) -> bool:
        return self.mask != 0 and not self.mask & 1

    @property
    def endpoint_sums(self) -> tuple[int, ...]:
        if not self.endpoint:
            raise ValueError("the endpoint projection was not requested")
        return tuple(value for value in range(19) if self.mask & (2 << value))

    def normalized_factors(
        self, returns: int, source_q: int
    ) -> tuple[tuple[tuple[int, int], tuple[int, int]], ...]:
        inverse = pow(2, -returns, 99)

        def lifted(value: int) -> tuple[int, int]:
            residue = value % 99
            return (residue, 0) if residue <= 49 else (0, 99 - residue)

        constant = lifted(17 * inverse - 17)
        return tuple(
            (constant, lifted((value - 17 * returns) * inverse - source_q))
            for value in self.endpoint_sums
        )


def guard_projection(
    ledger: ResourceLedger,
    scratch_owner: int,
    interior: bytes,
    returns: int,
    *,
    endpoint: bool = False,
    node_cap: int = _MAX_GUARD_NODES,
) -> GuardProjection | None:
    if not 1 <= returns <= 512 or not interior or not 1 <= node_cap <= _MAX_GUARD_NODES:
        return None
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        return None
    native = _load()
    if native is None:
        return None

    slots = 320 * node_cap + len(interior) + 128 * (2 * returns + 1)
    if slots > _SCRATCH_CAP:
        return None
    with ExitStack() as stack:
        if not _reserve(stack, ledger, scratch_owner, slots):
            return None
        mask, nodes, appends = native.guard98(interior, returns, endpoint, node_cap)
        if not 0 < mask < (1 << (20 if endpoint else 2)) or nodes + appends > node_cap:
            raise RuntimeError("invalid native conditional guard projection")
        return GuardProjection(mask, nodes, appends, endpoint)
