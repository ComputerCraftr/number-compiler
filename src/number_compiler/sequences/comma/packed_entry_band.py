"""A signed decimal band issued by the existing compressed Entry lease."""

from __future__ import annotations

from collections.abc import Generator
from typing import TYPE_CHECKING, NamedTuple

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.cycle_entry_readout import CycleEntryCut
from number_compiler.sequences.comma.decimal_collar import _DECIMAL_ASCII
from number_compiler.sequences.comma.literal_query_cut import MAX_RATIONAL_BAND_DIGITS
from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut

if TYPE_CHECKING:
    from number_compiler.sequences.comma.entry_decimal import Charge
    from number_compiler.sequences.comma.rankfree_query_owner import (
        DecimalView,
        RankFreeCommaTerm,
    )

_MAX_EDGE_BITS = 144
_SMALL_SHIFT = 48
_FROM_ASCII = bytes.maketrans(b"0123456789", bytes(range(10)))


def fixed_motif_carry(
    transfer: int, radix: int, inlet: int, lower: int, upper: int
) -> int | None:
    """Power an identical carry action on a closed interval of width at most radix.

    This only verifies the arithmetic closure. The caller must authenticate
    the physical repeated action and all of its seams before using the result.
    """
    if radix <= 1 or not lower <= inlet <= upper or upper - lower > radix:
        return None
    if (transfer + lower) // radix < lower or (transfer + upper) // radix > upper:
        return None
    return (transfer + (transfer + inlet) // radix) // radix


def _edge(value: int, width: int = 0) -> bytes:
    if not value and not width:
        return b""
    return str(value).zfill(width).encode("ascii")[::-1].translate(_FROM_ASCII)


class PackedEntryBand(NamedTuple):
    """One source action with packed digit bytes at its bounded edges.

    The middle is the identical zero-input action at each decimal position.
    The low edge supplies its signed inlet, which is also its outlet. The
    upper edge incorporates that outlet before the next zero-input span.
    """

    source: CycleEntryCut
    low: bytes
    shift: int
    carry: int
    high: bytes
    top: int
    leading: int

    def _pieces(self) -> tuple[tuple[int, int, bytes | int], ...]:
        low_end, high_end = len(self.low), self.shift + len(self.high)
        return (
            (0, low_end, self.low),
            (low_end, self.shift, -9 * self.carry),
            (self.shift, high_end, self.high),
            (high_end, self.top, 0),
            (self.top, self.top + 1, bytes((self.leading,))),
        )

    def read(self, start: int, count: int) -> bytes:
        stop = start + count
        if len(self.low) <= start and stop <= self.shift:
            return bytes((-9 * self.carry,)) * count
        if (
            start > self.top
            or self.shift + len(self.high) <= start
            and stop <= self.top
        ):
            return bytes(count)
        blocks = []
        for at, end, part in self._pieces():
            first, last = max(at, start), min(end, stop)
            if first < last:
                blocks.append(
                    part[first - at : last - at]
                    if isinstance(part, bytes)
                    else bytes((part,)) * (last - first)
                )
        outside = stop - max(start, self.top + 1)
        if outside > 0:
            blocks.append(bytes(outside))
        return b"".join(blocks)

    def render(self) -> str:
        return (
            self.read(0, self.top + 1)[::-1].translate(_DECIMAL_ASCII).decode("ascii")
        )

    def stream(self, charge: Charge) -> Generator[int, None, None]:
        for at, end, part in self._pieces():
            for position in range(at, end, 16):
                charge(1)
                size = min(16, end - position)
                if isinstance(part, bytes):
                    yield from part[position - at : position - at + size]
                else:
                    yield from bytes((part,)) * size


def _compile(view: CycleEntryCut) -> PackedEntryBand | None:
    multiplier = view.multiplier
    a = multiplier * view.offset.coefficient
    b = multiplier * view.offset.collar + view.beta
    shift = view.offset.exponent if a else 0
    if (
        multiplier != 46
        or view.sector.leading != 1
        or max(a.bit_length(), abs(b).bit_length()) > _MAX_EDGE_BITS
    ):
        return None
    if shift <= _SMALL_SHIFT:
        lower = a * 10**shift + b
        if lower < 0:
            return None
        low = _edge(lower)
        shift, carry, high = len(low), 0, b""
    else:
        # The bounded signed correction fits below the distant shift. Split
        # only its finite edge, leaving a physical zero-input span.
        magnitude = -b - 1 if b < 0 else b
        width = len(str(magnitude)) if magnitude else 0
        carry, remainder = divmod(b, 10**width)
        if fixed_motif_carry(0, 10_000, carry, -1, 0) != carry or a + carry < 0:
            return None
        low, high = _edge(remainder, width), _edge(a + carry)
    if len(low) > shift or shift + len(high) > view.exponent:
        return None
    return PackedEntryBand(
        view, low, shift, carry, high, view.exponent, view.sector.leading
    )


def issued_entry_band(
    owner: RankFreeCommaTerm, view: DecimalView | None
) -> PackedEntryBand | None:
    """Get a whole band under the query owner's already checked source lease."""
    if not isinstance(view, CycleEntryCut):
        return None
    retained = owner._entry_band
    if retained is not None:
        if retained.source is not view:
            raise PermissionError("packed band has a foreign Entry source")
        return retained
    reservation = owner._decimal_reservation
    if reservation is None:
        raise PermissionError("packed band has no Entry reservation")
    try:
        reservation.reserve(entries=1, nodes=64)
    except BlockContextBudgetExceeded:
        return None
    retained = None
    try:
        owner._charge(1)
        source_bits = (
            view.offset.coefficient.bit_length()
            + abs(view.offset.collar).bit_length()
            + abs(view.beta).bit_length()
        )
        shift = view.offset.exponent
        owner._charge_bits(
            source_bits + shift.bit_length() + 4 * min(_SMALL_SHIFT, shift)
        )
        compiled = _compile(view)
        view.require_active()
        retained = compiled
    finally:
        if retained is None:
            reservation.release(entries=1, nodes=64)
    if retained is not None:
        owner._entry_band = retained
        owner.ledger.bump(keys.COMMA_DECIMAL_ENTRY_BAND_BUILDS)
    return retained


def read_entry_band(
    owner: RankFreeCommaTerm, view: DecimalView | None, start: int, count: int
) -> tuple[int, ...] | None:
    rational = view if isinstance(view, RationalEntryCut) else None
    if not isinstance(view, CycleEntryCut) and not (
        rational is not None and 16 < count <= MAX_RATIONAL_BAND_DIGITS
    ):
        return None
    reservation = owner._decimal_reservation
    if reservation is None:
        raise PermissionError("packed band has no Entry reservation")
    nodes = 8 + 2 * count
    if rational is not None:
        nodes += 8 * ((rational.operand_bits + 63) // 64)
    try:
        reservation.reserve(nodes=nodes)
    except BlockContextBudgetExceeded:
        return None
    try:
        if rational is not None:
            result = rational.word(
                start,
                count,
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
                report=owner.ledger.bump,
            )
            owner._validate_decimal_cut()
            owner.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_BAND_READS)
            return result
        band = issued_entry_band(owner, view)
        if band is None:
            return None
        owner._charge((count + 15) // 16)
        result = tuple(band.read(start, count))
        band.source.require_active()
        owner.ledger.bump(keys.COMMA_DECIMAL_ENTRY_BAND_READS)
        return result
    finally:
        reservation.release(nodes=nodes)
