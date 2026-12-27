"""Source-bound finite selected widths from a clear wake and two edge faces."""

from __future__ import annotations

import os
from collections.abc import Callable
from typing import TYPE_CHECKING, TypeGuard, cast

from number_compiler.arithmetic.automata.hasse_phase import SelectedWidth
from number_compiler.kernels import (
    reflected_decimal_edge_kernel,
    reflected_multiply_module,
)
from number_compiler.resources.metric_keys import five_reverse as keys

from .padded_edge import FIVE_PADDED_EDGE, FIVE_PADDED_WAKE, five_padded_origin
from .padded_train import wake_selection

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    from .term import FiveReverseTerm


def _packet_tuple(value: object) -> TypeGuard[tuple[object, ...]]:
    return type(value) is tuple


def _tick_row(value: object) -> TypeGuard[tuple[int, ...]]:
    return (
        _packet_tuple(value) and len(value) == 25 and all(type(d) is int for d in value)
    )


def selected_wake_width(
    owner: FiveReverseTerm,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    validate: Callable[[], None],
) -> SelectedWidth | None:
    """Read one bounded ordered action, without claiming a repeat."""
    ticks = 24 if demand.has_selection_at_or_after(12) else 12
    if (
        owner.generation != 0
        or owner.max_steps < ticks
        or not 177 <= owner.seed.bit_length() <= 4096
        or os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH") != "1"
    ):
        return None
    if reflected_decimal_edge_kernel() is None:
        return None
    module = reflected_multiply_module()
    kernel = getattr(module, "advance_five_width_edges", None)
    if kernel is None:
        return None
    width_bound = (owner.seed.bit_length() * 30103 + 99999) // 100000 + 1
    with owner.reserve_scratch(
        entries=4 * width_bound + 128, nodes=4 * width_bound + 128
    ):
        validate()
        try:
            digits = str(owner.seed)
        except ValueError:
            return None
        width = len(digits)
        halo = 3 + 2 * ticks
        if (
            width < 2 * halo
            or (10 ** (width + ticks) - 1).bit_length() > owner.max_state_bits
        ):
            return None
        low = bytes(int(d) for d in reversed(digits[-halo:]))
        high = bytes(int(d) for d in digits[:halo])
        edge = bytes(FIVE_PADDED_EDGE)
        owner.resource_ledger.bump(
            keys.FIVE_REVERSE_TWO_END_SOURCE_DIGITS, width + 2 * halo + len(edge)
        )
        if low[: len(edge)] != edge:
            return None
        clearance = 0
        for digit in low[len(edge) :]:
            if digit != 3:
                break
            clearance += 1
        owner.resource_ledger.bump(
            keys.FIVE_REVERSE_TWO_END_SOURCE_DIGITS,
            clearance + int(len(edge) + clearance < len(low)),
        )
        pairs = ticks // 2
        if (
            clearance < 2 * pairs + 1
            or wake_selection(clearance, pairs).copies != pairs
        ):
            return None
        # The normalized phase-zero output includes one new wake per six
        # pairs and one clear sentinel.  Its raw end must stay inside the
        # originally issued clear face after the exact crop.
        projected = len(edge) + (pairs // 6) * len(FIVE_PADDED_WAKE) + 1
        if five_padded_origin(pairs) + projected > len(edge) + clearance:
            return None
        if ticks == 12:
            packet = cast(tuple[object, ...], kernel(high, low, width, width + ticks))
        else:
            packet = cast(
                tuple[object, ...], kernel(high, low, width, width + ticks, ticks)
            )
        if type(packet) is not tuple or len(packet) != 8:
            raise ValueError("five-width edge response is malformed")
        out_high, out_low, out_width, cells, examined, attempted, records, refusal = (
            packet
        )
        if (
            type(cells) is not int
            or not 0 <= cells <= 2 * ticks * halo
            or type(examined) is not int
            or not 0 <= examined <= 2 * ticks * halo
            or type(attempted) is not int
            or not 0 <= attempted <= ticks
            or not _packet_tuple(records)
            or len(records) > attempted
            or refusal not in ("none", "halo", "width", "overlap")
        ):
            raise ValueError("five-width edge response has invalid work")
        owner.resource_ledger.bump(keys.FIVE_REVERSE_TWO_END_CELLS, cells)
        owner.resource_ledger.bump(keys.FIVE_REVERSE_TWO_END_SOURCE_DIGITS, examined)
        validate()
        if refusal != "none":
            if attempted != len(records) + 1:
                raise ValueError("five-width edge refusal has invalid chronology")
            return SelectedWidth(
                None, attempted, reason=f"five-width edge {refusal} refusal"
            )
        if (
            attempted != ticks
            or len(records) != ticks
            or type(out_high) is not bytes
            or type(out_low) is not bytes
            or not 5 <= len(out_high) == len(out_low) <= halo
            or type(out_width) is not int
            or not 2 * len(out_high) <= out_width <= width + ticks
            or not out_high[0]
            or max(out_high) > 9
            or max(out_low) > 9
        ):
            raise ValueError("five-width edge response has invalid geometry")
        current = width
        head = high[:2]
        low_prefix = low
        remaining = halo
        residue = 0
        out_ht = out_lt = -1
        checked_cells = checked_scans = 0
        for tick, row in enumerate(records):
            if not _tick_row(row):
                raise ValueError("five-width edge response has invalid chronology")
            (
                before,
                after,
                zeros,
                inlet,
                adjacent,
                h0,
                h1,
                birth,
                carry,
                following,
                a0,
                a1,
                b0,
                b1,
                ht,
                hc,
                lt,
                lc,
                b2,
                b3,
                b4,
                hp,
                lp,
                out_ht,
                out_lt,
            ) = row
            if zeros + 2 >= len(low_prefix):
                return SelectedWidth(
                    None, attempted, reason="five-width low seam exceeds retained face"
                )
            if (
                before != current
                or (h0, h1) != tuple(head)
                or zeros < 0
                or (inlet, adjacent, following) != tuple(low_prefix[zeros : zeros + 3])
                or inlet == 0
                or any(low_prefix[:zeros])
                or any(
                    not 0 <= d <= 9
                    for d in (
                        inlet,
                        adjacent,
                        h0,
                        h1,
                        following,
                        ht,
                        lt,
                        b2,
                        b3,
                        b4,
                        hp,
                        lp,
                    )
                )
                or birth != inlet // 2
                or carry != h0 // 2
                or hc != ht // 2
                or lc != lt // 2
                or after != before - zeros + int(birth != 0)
                or b0 != (5 * h0) % 10
                or b1 != (5 * h1 + carry) % 10
                or out_ht != 5 * (lp % 2) + lc
                or out_lt != (5 * ht + hp // 2) % 10
            ):
                raise ValueError(
                    "five-width edge response has invalid physical transition"
                )
            expected0 = birth if birth else 5 * (inlet % 2) + adjacent // 2
            expected1 = (
                (5 * (inlet % 2) + adjacent // 2)
                if birth
                else (5 * (adjacent % 2) + following // 2)
            )
            if (a0, a1) != (expected0, expected1):
                raise ValueError("five-width edge response changed its ordered carry")
            remaining -= zeros + 1
            if remaining < 5 or 2 * remaining > after:
                raise ValueError("five-width edge response lost its source halo")
            checked_cells += 2 * remaining
            checked_scans += 2 * (zeros + 1)
            if demand.contains(tick):
                residue += channel.select(after - before)
            current, head = after, bytes((a0, a1))
            low_prefix = bytes((b0, b1, b2, b3, b4))
            if (tick + 1) % 12 == 0 and low_prefix != edge[:5]:
                raise ValueError("five-width edge changed the wake return phase")
        if (
            current != out_width
            or head != out_high[:2]
            or low_prefix != out_low[:5]
            or out_ht != out_high[-1]
            or out_lt != out_low[-1]
            or cells != checked_cells
            or examined != checked_scans
            or remaining != len(out_high)
        ):
            raise ValueError("five-width edge response has a mismatched terminal face")
        validate()
        return SelectedWidth(residue % 9, ticks, physical_admission_digits=width)
