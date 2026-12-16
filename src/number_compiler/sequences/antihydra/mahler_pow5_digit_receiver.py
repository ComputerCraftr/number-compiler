"""Bounded full-row digit projection for the ordered powers-of-five source."""

from __future__ import annotations

import os
from contextlib import AbstractContextManager, nullcontext
from decimal import Decimal
from sys import getsizeof
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.lifecycle import cleanup_on_error
from number_compiler.resources.metric_keys import antihydra as _policy_keys

from .mahler_cf_row_planning import row_prefix_words

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries
    from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import (
        SettledPow5Inlet,
    )
    from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
        ReciprocalTile,
    )
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )

MAX_POW5_EXPONENT = 4096
CLIP_LETTERS = 16


# The replaced action and its replacement can coexist during publication.
CLIP_WORDS = row_prefix_words(2, CLIP_LETTERS) + 2 * (
    (getsizeof((0, 0, 0, ())) + 3 * getsizeof(0) + 7) // 8
)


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
    _clip: (
        tuple[int, int, int, tuple[int, int, int, int], tuple[int, bool] | None] | None
    )
    _reservation: LedgerReservation | None
    _pending_reservation: LedgerReservation | None
    shared_cache: bool
    ledger: ResourceLedger

    def _reciprocal_clip(
        self, tile: ReciprocalTile, epoch: int, start: int, length: int
    ) -> Matrix2:
        # checked_segment authenticated this block and its MSD-first source.
        previous = self._clip
        if previous is not None and previous[:3] == (epoch, start, length):
            return Matrix2(previous[3])
        reservation = self._reservation
        assert reservation is not None
        if previous is None:
            try:
                reservation.reserve(nodes=CLIP_WORDS)
            except BlockContextBudgetExceeded:
                return tile.segment(start, length)
        rollback = (
            cleanup_on_error(lambda: reservation.release(nodes=CLIP_WORDS))
            if previous is None
            else nullcontext()
        )
        extra_charge = False

        def release_extra() -> None:
            if extra_charge:
                reservation.release(nodes=CLIP_WORDS)

        with rollback:
            with cleanup_on_error(release_extra):
                # The optional packed key is local to this authenticated source and
                # contains exact digits, including their represented width. It never
                # turns a content match into authority over another owner's handle.
                key = None
                if os.environ.get("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP") == "1":
                    if previous is not None and previous[4] is not None:
                        key = tile.packed_reversal_clip(start, length)
                    else:
                        try:
                            reservation.reserve(nodes=CLIP_WORDS)
                        except BlockContextBudgetExceeded:
                            pass
                        else:
                            extra_charge = True
                            key = tile.packed_reversal_clip(start, length)
                            if key is None:
                                reservation.release(nodes=CLIP_WORDS)
                                extra_charge = False
                    if (
                        key is not None
                        and previous is not None
                        and previous[4] is not None
                    ):
                        if length == previous[2] and key[0] == previous[4][0]:
                            a, b, c, d = previous[3]
                            result = Matrix2(
                                (a, c, b, d)
                                if key[1] != previous[4][1]
                                else (a, b, c, d)
                            )
                            self._clip = (epoch, start, length, result.entries, key)
                            return result
                result = tile.segment(start, length)
                # The extra charge follows the retained key, not the epoch.
                if previous is not None and previous[4] is not None and key is None:
                    reservation.release(nodes=CLIP_WORDS)
                # Keep immutable entries; returned Matrix2 objects cannot retarget it.
                self._clip = (epoch, start, length, result.entries, key)
        return result

    @staticmethod
    def settled_mod25_period(
        exponent: int, cut: int, width: int, prefix_rows: int
    ) -> tuple[MatrixEntries, MatrixEntries, int]:
        """Fold one settled period using its signed leading-digit half flip.

        The second half has the same lower decimal digits as the first half.
        Each leading digit changes by +5 or -5, selecting the signed elementary
        jet at the receiving row. Ordered prefix conjugation transports the jet.
        """
        from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import (
            SettledPow5Inlet,
        )

        return Pow5DigitReceiver.settled_mod25_inlet(
            SettledPow5Inlet(exponent, cut), width, prefix_rows
        )

    @staticmethod
    def settled_mod25_inlet(
        source: SettledPow5Inlet, width: int, prefix_rows: int
    ) -> tuple[MatrixEntries, MatrixEntries, int]:
        """Compile from the checked source pair shared with the rotor guard."""
        from number_compiler.arithmetic.fields.ordered_matrix import (
            apply_mod25_trace_zero_jet,
            multiply_entries,
        )

        cut = source.cut
        require_integer(width, "band width", 1, cut)
        period = source.period
        require_integer(prefix_rows, "period prefix rows", 0, period)
        half = period // 2
        modulus = 10**cut
        residue = source.half_return_residue()
        # The native terminal consumes the same checked half-sheet as the
        # portable receiver, without calling back for each source row.
        from number_compiler.kernels import native_continuant_module

        terminal = getattr(native_continuant_module(), "settled_mod25_period", None)
        if half * width >= 64 and callable(terminal):
            return cast(
                "tuple[MatrixEntries, MatrixEntries, int]",
                terminal(residue, cut, width, prefix_rows),
            )
        discard = 10 ** (cut - width)
        initial_place = 10 ** (width - 1)
        full = (1, 0, 0, 1)
        prefix = full
        jet = (0, 0, 0)
        prefix_jet = jet
        target = prefix_rows if prefix_rows <= half else prefix_rows - half
        determinant = 1
        for row in range(half):
            if row == target:
                prefix, prefix_jet = full, jet
            a, b, c, d = full
            x, y, z = jet
            sign = 1 if residue // (modulus // 10) < 5 else -1
            weight = sign * determinant
            jet = (
                (x - weight * a * c) % 5,
                (y + weight * a * a) % 5,
                (z - weight * c * c) % 5,
            )
            digit = residue // discard
            place = initial_place
            while place:
                coefficient, digit = divmod(digit, place)
                coefficient += 1
                a, b, c, d = (
                    (a * coefficient + b) % 25,
                    a,
                    (c * coefficient + d) % 25,
                    c,
                )
                place //= 10
            full = (a, b, c, d)
            if width & 1:
                determinant = -determinant
            residue = residue * 5 % modulus
        if target == half:
            prefix, prefix_jet = full, jet

        def join(left: MatrixEntries, right: MatrixEntries) -> MatrixEntries:
            a, b, c, d = multiply_entries(left, right)
            return a % 25, b % 25, c % 25, d % 25

        result = join(full, apply_mod25_trace_zero_jet(full, jet))
        if prefix_rows > half:
            prefix = join(full, apply_mod25_trace_zero_jet(prefix, prefix_jet))
            joins = 4
        else:
            joins = 2
        return result, prefix, joins

    def authenticate_block(self, block: Pow5OrderedBlock, epoch: int) -> None:
        raise NotImplementedError

    def checked_temporal_start(self, block: Pow5OrderedBlock, epoch: int) -> int:
        """Bind a settled temporal inlet to one complete reciprocal source row."""
        self.authenticate_block(block, epoch)
        tile = self._tile
        if (
            not self._reciprocal
            or tile is None
            or tile.first_exponent != self._exponent
            or self._exponent < 5
            or self._offset != 0
            or tile.start != 0
            or tile.widths != (self._width,)
            or tile.length != self._width
            or tile.quotient != self._value
        ):
            raise ValueError("temporal prefix requires one settled physical source row")
        return self._exponent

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
            raise BudgetExhausted(f"output exceeds --max-output-bits ({max_bits})")
        tile, block = self._tile, self._block
        if block is not None:
            self.authenticate_block(block, self._epoch)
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
                    raise BudgetExhausted(
                        f"output exceeds --max-output-bits ({max_bits})"
                    )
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
                raise BudgetExhausted(f"output exceeds --max-output-bits ({max_bits})")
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
