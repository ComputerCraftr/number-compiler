"""Bounded full-row digit projection for the ordered powers-of-five source."""

from __future__ import annotations

from contextlib import AbstractContextManager
from decimal import Decimal
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.lifecycle import cleanup_on_error
from number_compiler.resources.metric_keys import antihydra as _policy_keys

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
        ReciprocalTile,
    )
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )

MAX_POW5_EXPONENT = 4096


class Pow5DigitReceiver:
    """Add direct, source-owned decimal row admission to the ordered source."""

    _closed: bool
    _reciprocal: bool
    _spatial_value: bool
    _epoch: int
    _exponent: int
    _offset: int
    _width: int
    _value: int
    _threshold: int
    _source_binding: tuple[int, int, int, int, int] | None
    _tile: ReciprocalTile | None
    _tile_binding: tuple[object, ...] | None
    _block: Pow5OrderedBlock | None
    _clip: tuple[int, int, int, tuple[int, int, int, int]] | None
    _reservation: LedgerReservation | None
    _pending_reservation: LedgerReservation | None
    shared_cache: bool
    ledger: ResourceLedger

    def _authenticate(self, block: Pow5OrderedBlock, epoch: int) -> None:
        raise NotImplementedError

    def _reserve_candidate(
        self, node_bound: int, *, entry_bound: int = 0
    ) -> AbstractContextManager[LedgerReservation]:
        raise NotImplementedError

    @staticmethod
    def _reciprocal_snapshot(tile: ReciprocalTile) -> tuple[object, ...]:
        product = tile.retained_product
        return (
            tile,
            tile.quotient,
            tile.widths,
            tile.start,
            tile.length,
            None if product is None else product.entries,
            None if product is None else product.modulus,
            tile.first_exponent,
            tile.first_row_prefix,
            tile.index_last,
            tile.last_prefixes,
            tile.retain_row_prefixes,
            tile.row_prefixes,
            tile.defer_product,
            tile.retained_digits,
        )

    def _publish_reciprocal(
        self,
        tile: ReciprocalTile,
        reservation: LedgerReservation,
        state: tuple[int, int, int, int, int],
        *,
        spatial_value: bool,
    ) -> Pow5OrderedBlock:
        from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
            Pow5OrderedBlock,
        )

        block = Pow5OrderedBlock(cast("Pow5OrderedBlockSource", self), self._epoch + 1)

        def revoke() -> None:
            self._closed = True
            self._block = None
            self._tile = None
            self._tile_binding = None
            self._source_binding = None
            self._value = 0

        with cleanup_on_error(revoke):
            self._block = None
            self._clip = None
            if self._reservation is not None:
                self._reservation.close()
            self._reservation = reservation
            self._pending_reservation = None
            self._tile = tile
            self._tile_binding = self._reciprocal_snapshot(tile)
            self._block = block
            self._spatial_value = spatial_value
            self._value, self._exponent, self._offset, self._width, self._threshold = (
                state
            )
            self._source_binding = state
            self._epoch += 1
        return block

    def row_digits(self, exponent: int, *, max_bits: int) -> bytes:
        """Issue one full MSD-first decimal row from its exact source action."""
        from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
            ReciprocalTile,
        )

        require_integer(exponent, "power-of-five exponent", 0, MAX_POW5_EXPONENT)
        require_integer(max_bits, "max output bits", 1)
        if self._closed:
            raise RuntimeError("ordered CF source is closed")
        if not self._reciprocal:
            raise ValueError("direct decimal rows require reciprocal source admission")
        if 2 * exponent >= max_bits:
            raise ValueError(f"output exceeds --max-output-bits ({max_bits})")
        tile, block = self._tile, self._block
        if block is not None:
            self._authenticate(block, self._epoch)
        elif tile is not None or self._tile_binding is not None:
            raise ValueError("reciprocal CF block source binding changed")
        if (
            self._value,
            self._exponent,
            self._offset,
            self._width,
            self._threshold,
        ) != self._source_binding:
            raise ValueError("reciprocal CF source cursor binding changed")
        if self.shared_cache and tile is not None and block is not None:
            if (
                tile.first_exponent == exponent
                and tile.start == 0
                and len(tile.widths) == 1
                and tile.length == tile.widths[0]
            ):
                if tile.quotient.bit_length() > max_bits:
                    raise ValueError(f"output exceeds --max-output-bits ({max_bits})")
                digits = tile.retained_digits
                if digits is None:
                    reservation = self._reservation
                    if reservation is None:
                        raise ValueError(
                            "reciprocal CF tile lost its resource reservation"
                        )
                    active_reservation = reservation
                    words = 8 + (tile.length + 7) // 8
                    active_reservation.reserve(nodes=words)
                    with cleanup_on_error(
                        lambda: active_reservation.release(nodes=words)
                    ):
                        digits = format(Decimal(tile.quotient), "f").encode("ascii")
                        if len(digits) != tile.length:
                            raise ValueError("reciprocal CF source width changed")
                        object.__setattr__(tile, "retained_digits", digits)
                        self._tile_binding = self._reciprocal_snapshot(tile)
                    self.ledger.bump(_policy_keys.MAHLER_CF_DIRECT_ROW_SOURCE_READS)
                self.ledger.bump(_policy_keys.MAHLER_CF_DIRECT_ROW_TILE_HITS)
                return digits

        # Reserve both the bounded integer and decimal response before source
        # acquisition. This path seeks the requested row directly.
        with self._reserve_candidate(
            128 + (3 * exponent + 63) // 64 + exponent
        ) as reservation:
            value = 5**exponent
            if value.bit_length() > max_bits:
                raise ValueError(f"output exceeds --max-output-bits ({max_bits})")
            digits = format(Decimal(value), "f").encode("ascii")
            width = len(digits)
            candidate = ReciprocalTile(
                value, (width,), 0, width, exponent, defer_product=True
            )
            object.__setattr__(candidate, "retained_digits", digits)
            self._publish_reciprocal(
                candidate,
                reservation,
                (value, exponent, 0, width, 10**width),
                spatial_value=False,
            )
            self.ledger.bump(_policy_keys.MAHLER_CF_DIRECT_ROW_ISSUANCES)
            return digits


def pow5_row_digits(
    exponent: int,
    *,
    max_bits: int,
    shared_cache: bool = True,
    ledger: ResourceLedger | None = None,
) -> bytes:
    """Project one bounded row through the ordered source's digit receiver."""
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )

    with Pow5OrderedBlockSource(
        ResourceLedger() if ledger is None else ledger,
        reciprocal=True,
        shared_cache=shared_cache,
    ) as source:
        return source.row_digits(exponent, max_bits=max_bits)
