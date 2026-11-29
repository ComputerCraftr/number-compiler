"""Exact adjacent physical pair windows sharing source-bound causal cones."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.kernels import checked_decimal_edges, reflected_decimal_edge_kernel
from number_compiler.resources.metric_keys import double_reverse as keys

from .temporal_bank_output_morphism import frame_from_digits

if TYPE_CHECKING:
    from .protected_temporal_bank import PeriodicBankFrame
    from .source_bound_bank import DoubleReverseBankMixin, PointedBankSource


def batch_admitted(source: PointedBankSource, count: int) -> bool:
    """Decline the optional wider scratch path before opening any cone."""
    ledger = source.ledger
    return count > 1 and ledger.max_nodes is None and ledger.max_cache_entries is None


def paired_window_frames(
    source: PointedBankSource,
    coordinates: tuple[int, int, int, int, int],
    *,
    source_owner: DoubleReverseBankMixin | None = None,
) -> list[PeriodicBankFrame]:
    """Read both reflected banks and their next physical F-row in order."""
    if source_owner is not None:
        native_frames = _native_edge_frames(source, coordinates, source_owner)
        if native_frames is not None:
            return native_frames
    start, count, birth_left, birth_right, next_width = coordinates
    frames: list[PeriodicBankFrame] = []
    engine = source.engine
    for offset in range(0, count, 18):
        size = min(18, count - offset)
        position = start + offset
        following = position + birth_left
        with source.ledger.reservation(
            source.scratch_owner, entries=4 * size, nodes=4 * size
        ):
            left = engine.pointed_window(
                source.root, source.f_steps, source.phase, position, size
            )
            right = engine.pointed_window(
                source.root,
                source.f_steps,
                source.phase,
                source.width_out - position - size,
                size,
            )
            next_left = engine.pointed_window(
                source.root, source.f_steps + 1, source.phase, following, size
            )
            next_right = engine.pointed_window(
                source.root,
                source.f_steps + 1,
                source.phase,
                next_width - following - size,
                size,
            )
            for a, b, c, d in zip(
                left, reversed(right), next_left, reversed(next_right), strict=True
            ):
                frames.append(
                    frame_from_digits((a, b), (c, d), birth_left, birth_right)
                )
    return frames


def _native_edge_frames(
    source: PointedBankSource,
    coordinates: tuple[int, int, int, int, int],
    source_owner: DoubleReverseBankMixin,
) -> list[PeriodicBankFrame] | None:
    start, count, birth_left, birth_right, next_width = coordinates
    ticks = 2 * source.f_steps
    stop = start + count
    reach = stop + birth_left
    if source.physical_prefix or not 32 <= ticks <= 512 or stop > 64:
        return None
    extent = reach + 2 * (ticks + 2)
    width = source.width_in
    if 2 * extent > width:
        return None
    kernel = reflected_decimal_edge_kernel()
    if kernel is None:
        return None
    source_owner.validate_source_binding()
    original_lsd = source_owner.source_digits
    if (
        source_owner.source_adapter.temporal_hashlife is not source.engine
        or source_owner.source_root != source.root
        or len(original_lsd) != width
    ):
        raise ValueError("2rev10 edge request has a foreign source owner")
    # The issued C0 width clock is nondecreasing. The clipped transition also
    # checks the exact width before accepting each physical row.
    amount = 8 * extent + 4 * count + 128
    with source.ledger.reservation(source.scratch_owner, entries=amount, nodes=amount):
        high = bytes(reversed(original_lsd[-extent:]))
        low = bytes(original_lsd[:extent])
        response = kernel(high, low, width, ticks, 2, next_width)
        current = checked_decimal_edges(
            response,
            extent=extent,
            width_limit=next_width,
            cell_limit=2 * extent * ticks,
        )
        source.ledger.bump(keys.DOUBLE_REVERSE_TWO_END_CELLS, response[3])
        if current is None:
            return None
        high, low, current_width = current
        if current_width != source.width_out:
            raise ValueError("2rev10 edge result violates its issued width clock")
        if len(high) < stop:
            return None
        response = kernel(high, low, current_width, 2, 2, next_width)
        following = checked_decimal_edges(
            response,
            extent=len(high),
            width_limit=next_width,
            cell_limit=4 * len(high),
        )
        source.ledger.bump(keys.DOUBLE_REVERSE_TWO_END_CELLS, response[3])
        if following is None:
            return None
        next_high, next_low, end_width = following
        if end_width != next_width:
            raise ValueError("2rev10 edge result violates its issued width clock")
        if len(next_high) < reach:
            return None
        frames = [
            frame_from_digits(
                (high[i], low[i]),
                (next_high[i + birth_left], next_low[i + birth_left]),
                birth_left,
                birth_right,
            )
            for i in range(start, stop)
        ]
        source.ledger.bump(keys.DOUBLE_REVERSE_TWO_END_NEXT_TICKS, 2)
        return frames
