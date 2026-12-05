"""A signed decimal band issued by the existing compressed Entry lease."""

from __future__ import annotations

from collections.abc import Generator
from typing import TYPE_CHECKING, NamedTuple

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.cycle_entry_readout import CycleEntryCut
from number_compiler.sequences.comma.decimal_collar import DECIMAL_ASCII
from number_compiler.sequences.comma.literal_query_cut import MAX_RATIONAL_BAND_DIGITS
from number_compiler.sequences.comma.native_tile_receiver import NativeTileReceiver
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
_WORD_DIGITS = 16
_WORD_RADIX = 10**_WORD_DIGITS
_APERTURE = 4 * _WORD_DIGITS
_REPEAT = (_WORD_RADIX**4 - 1) // (_WORD_RADIX - 1)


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

    def digit(self, position: int) -> int:
        if position < self.shift:
            return self.low[position] if position < len(self.low) else -9 * self.carry
        offset = position - self.shift
        if offset < len(self.high):
            return self.high[offset]
        return self.leading if position == self.top else 0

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
        blocks: list[bytes] = []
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
        return self.read(0, self.top + 1)[::-1].translate(DECIMAL_ASCII).decode("ascii")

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


class RationalBandAction(NamedTuple):
    """One checked normalized operand and its ordered signed carry action."""

    source: RationalEntryCut
    start: int
    transfer: int
    inlet: int
    settled: int
    first: bytes
    second: bytes
    steady: bytes

    def covers(self, start: int, count: int) -> bool:
        return self.start <= start and start + count <= self.start + _APERTURE

    def read(self, start: int, count: int) -> bytes:
        offset = start - self.start
        word, digit = divmod(offset, _WORD_DIGITS)
        if digit + count <= _WORD_DIGITS:
            source = (
                self.first if word == 0 else self.second if word == 1 else self.steady
            )
            return source[digit : digit + count]
        return (self.first + self.second + self.steady * 2)[offset : offset + count]


def rational_action_digits(
    owner: RankFreeCommaTerm, width: int
) -> Generator[int, None, None]:
    """Traverse admitted apertures as units-first bands, with the usual miss path."""
    for start in range(0, width, _APERTURE):
        yield from owner.read_digit_band(start, min(_APERTURE, width - start))


class PackedEntryBandReceiver(NativeTileReceiver):
    """Packed source readouts owned by the existing checked decimal lease."""

    _decimal_view: DecimalView | None
    _entry_band: PackedEntryBand | None
    _rational_band: RationalBandAction | None
    _rational_refusal: int | None

    def _issued_entry_band(self, view: DecimalView | None) -> PackedEntryBand | None:
        """Get a whole band under the query owner's already checked source lease."""
        if not isinstance(view, CycleEntryCut):
            return None
        if self._decimal_view is not view:
            raise PermissionError("packed band has a foreign Entry source")
        retained = self._entry_band
        if retained is not None:
            if retained.source is not view:
                raise PermissionError("packed band has a foreign Entry source")
            return retained
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("packed band has no Entry reservation")
        try:
            reservation.reserve(entries=1, nodes=64)
        except BlockContextBudgetExceeded:
            return None
        retained = None
        try:
            self._charge(1)
            source_bits = (
                view.offset.coefficient.bit_length()
                + abs(view.offset.collar).bit_length()
                + abs(view.beta).bit_length()
            )
            shift = view.offset.exponent
            self._charge_bits(
                source_bits + shift.bit_length() + 4 * min(_SMALL_SHIFT, shift)
            )
            compiled = _compile(view)
            view.require_active()
            retained = compiled
        finally:
            if retained is None:
                reservation.release(entries=1, nodes=64)
        if retained is not None:
            self._entry_band = retained
            self.ledger.bump(keys.COMMA_DECIMAL_ENTRY_BAND_BUILDS)
        return retained

    def _read_entry_band(
        self, view: DecimalView | None, start: int, count: int
    ) -> tuple[int, ...] | None:
        if not isinstance(view, CycleEntryCut):
            return None
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("packed band has no Entry reservation")
        nodes = 0 if count == 1 else 8 + 2 * count
        if nodes:
            try:
                reservation.reserve(nodes=nodes)
            except BlockContextBudgetExceeded:
                return None
        try:
            band = self._issued_entry_band(view)
            if band is None:
                return None
            self._charge((count + 15) // 16)
            result = (
                (band.digit(start),) if count == 1 else tuple(band.read(start, count))
            )
            band.source.require_active()
            self.ledger.bump(keys.COMMA_DECIMAL_ENTRY_BAND_READS)
            return result
        finally:
            if nodes:
                reservation.release(nodes=nodes)

    def _rational_action(
        self, view: RationalEntryCut, start: int
    ) -> RationalBandAction | None:
        issued = view.normalized_operand(
            start,
            _APERTURE,
            charge_work=self._charge,
            charge_bits=self._charge_bits,
            report=self.ledger.bump,
        )
        if issued is None:
            return None
        operand, inlet = issued
        motif, remainder = divmod(operand, _REPEAT)
        if remainder or not 0 < motif < _WORD_RADIX - 1:
            return None
        # Periodicity is checked on the normalized input, before multiplication.
        # The published successor is the composition of four identical transfers.
        transfer = view.multiplier * motif
        bound = view.multiplier + 1
        settled = fixed_motif_carry(transfer, _WORD_RADIX, inlet, -bound, bound)
        if settled is None:
            return None
        next_carry, first = divmod(transfer + inlet, _WORD_RADIX)
        second_carry, second = divmod(transfer + next_carry, _WORD_RADIX)
        outlet, steady = divmod(transfer + second_carry, _WORD_RADIX)
        if second_carry != settled or outlet != settled:
            return None
        self._charge(1)
        self._charge_bits(operand.bit_length() + 4 * transfer.bit_length())
        return RationalBandAction(
            view,
            start,
            transfer,
            inlet,
            settled,
            *(_edge(word, _WORD_DIGITS) for word in (first, second, steady)),
        )

    def _extend_rational_action(
        self, action: RationalBandAction, start: int
    ) -> RationalBandAction | None:
        """Advance a sourced aperture by one word after checking the new seam."""
        if start != action.start + _WORD_DIGITS:
            return None
        view = action.source
        motif = view.normalized_band(
            action.start + _APERTURE,
            _WORD_DIGITS,
            charge_work=self._charge,
            charge_bits=self._charge_bits,
            report=self.ledger.bump,
        )
        if motif is None:
            return None
        if view.multiplier * motif != action.transfer:
            return None
        self._charge(1)
        self._charge_bits(action.transfer.bit_length() + abs(action.inlet).bit_length())
        next_inlet = (action.transfer + action.inlet) // _WORD_RADIX
        return RationalBandAction(
            view,
            start,
            action.transfer,
            next_inlet,
            action.settled,
            action.second,
            action.steady,
            action.steady,
        )

    def _read_rational_action(
        self, view: DecimalView | None, start: int, count: int
    ) -> tuple[int, ...] | None:
        """Reuse a certified source strip before opening per-word actions."""
        if not isinstance(view, RationalEntryCut):
            return None
        if self._decimal_view is not view:
            raise PermissionError("packed action has a foreign rational source")
        retained = self._rational_band
        if retained is not None and retained.source is not view:
            raise PermissionError("packed action has a foreign rational source")
        hit = retained is not None and retained.covers(start, count)
        extended = False
        if not hit and (
            not 32 <= count <= _APERTURE
            or start % _WORD_DIGITS
            or start + _APERTURE > view.exponent
            or self._rational_refusal == start
        ):
            return None
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("rational band has no Entry reservation")
        try:
            reservation.reserve(nodes=2 * count + 8)
        except BlockContextBudgetExceeded:
            return None
        try:
            if not hit:
                scratch = 48 + 12 * ((view.operand_bits + 63) // 64)
                try:
                    reservation.reserve(nodes=scratch + 24, entries=1)
                except BlockContextBudgetExceeded:
                    return None
                compiled = None
                try:
                    self.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_ACTION_CHECKS)
                    adjacent = (
                        retained is not None
                        and retained.source is view
                        and start == retained.start + _WORD_DIGITS
                    )
                    candidate = (
                        self._extend_rational_action(retained, start)
                        if adjacent and retained is not None
                        else self._rational_action(view, start)
                    )
                    extended = adjacent and candidate is not None
                    self._validate_decimal_cut()
                    compiled = candidate
                finally:
                    reservation.release(
                        nodes=scratch + (24 if compiled is None else 0),
                        entries=int(compiled is None),
                    )
                if compiled is None:
                    self._rational_refusal = start
                    return None
                if retained is not None:
                    reservation.release(nodes=24, entries=1)
                retained = self._rational_band = compiled
                self.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_ACTION_BUILDS)
            if retained is None or retained.source is not view:
                raise PermissionError("packed action has a foreign rational source")
            self._charge((count + _WORD_DIGITS - 1) // _WORD_DIGITS)
            result = tuple(retained.read(start, count))
            self._validate_decimal_cut()
            if hit or extended:
                self.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_ACTION_HITS)
            return result
        finally:
            reservation.release(nodes=2 * count + 8)

    def _read_wide_rational_band(
        self, view: RationalEntryCut, start: int, count: int
    ) -> tuple[int, ...] | None:
        """Read a demanded scalar band before opening any individual words."""
        if not 16 < count <= MAX_RATIONAL_BAND_DIGITS:
            return None
        if self._decimal_view is not view:
            raise PermissionError("rational band has a foreign Entry source")
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("comma rational band has no reservation")
        nodes = 8 + 2 * count + 8 * ((view.operand_bits + 63) // 64)
        try:
            reservation.reserve(nodes=nodes)
        except BlockContextBudgetExceeded:
            return None
        try:
            digits = view.word(
                start,
                count,
                charge_work=self._charge,
                charge_bits=self._charge_bits,
                report=self.ledger.bump,
            )
            self._validate_decimal_cut()
            self.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_BAND_READS)
            return digits
        finally:
            reservation.release(nodes=nodes)
