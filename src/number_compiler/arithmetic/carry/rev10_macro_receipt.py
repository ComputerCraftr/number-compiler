"""Bounded scratch admission and checked native decimal reversal receipts."""

from __future__ import annotations

import os
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import native_reverse as _keys

if TYPE_CHECKING:
    from number_compiler.resources.ledger import ResourceLedger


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
_NATIVE_MACRO_LENGTHS = (
    17,
    21,
    21 + len(_NATIVE_SPATIAL_KEYS),
    22 + len(_NATIVE_SPATIAL_KEYS),
)


def rev10_scratch_slots(width: int, steps: int, side: int) -> int:
    """Reserve the whole native call, including donor/receiver and checkpoint.

    The native flat memo allocates by capacity, not occupied entries. Keep
    the same conservative upper bound as Bank, plus the Cartier source
    plan, packed suffix states and caller/source-publication buffers. This
    is a pre-call reservation, not a post-hoc measurement of RSS.
    """
    extent = width + steps
    if side > 4:
        if os.environ.get("NUMBER_COMPILER_ENABLE_REV10_SPATIAL") != "1":
            # Only automatic protected intervals allocate a Cartier plan.
            base = 256 * (extent + 256)
            return base + (
                262144 + 8 * width if steps >= 512 and width >= 4 * steps else 0
            )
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
    spatial = counts[21:30]
    zero_strip = counts[30:]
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
    if zero_strip and zero_strip[0]:
        ledger.bump(_keys.NATIVE_ZERO_STRIP_ACTIONS, zero_strip[0])
    for key, value in zip(_NATIVE_MACRO_KEYS, counts[:17], strict=True):
        if value:
            ledger.bump(key, value)
    for key, value in zip(_NATIVE_MACRO_EXTRA_KEYS, extra, strict=False):
        if value:
            ledger.bump(key, value)
    for key, value in zip(_NATIVE_SPATIAL_KEYS, spatial, strict=False):
        if value:
            ledger.bump(key, value)
