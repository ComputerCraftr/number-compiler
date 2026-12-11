"""Bounded chronological ×5 actions with content-interned prefixes."""

from __future__ import annotations

import os
from collections.abc import Generator, Iterable, MutableMapping
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass
from sys import getsizeof
from types import TracebackType
from typing import TYPE_CHECKING, Self

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp import SLPNode
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    MatrixEntries,
    ordered_decimal_continuant,
)
from number_compiler.arithmetic.fields.radix import radix_width
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.lifecycle import cleanup_all, cleanup_on_error

from .mahler_cf_packed_segment import PackedPow5Row, packed_pow5_segment
from .mahler_cf_row_planning import (
    geometric_rows as _geometric_rows,
)
from .mahler_cf_row_planning import (
    pack_settled_decimal as _pack_settled_decimal,
)
from .mahler_cf_row_planning import (
    reciprocal_window as _reciprocal_window,
)
from .mahler_cf_row_planning import (
    row_prefix_words as _row_prefix_words,
)
from .mahler_pow5_digit_receiver import MAX_POW5_EXPONENT as _MAX_EXPONENT
from .mahler_pow5_digit_receiver import Pow5DigitReceiver

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.carry_spacetime_trace import (
        Pow5SpatialTrace,
    )
    from number_compiler.arithmetic.automata.ordered_spatial_band import (
        OrderedSpatialBand,
    )
    from number_compiler.sequences.antihydra.mahler_cf_context_action import (
        Pow5ContextAction,
    )
    from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
        ReciprocalTile,
    )
    from number_compiler.sequences.antihydra.mahler_cf_temporal_weight import (
        Pow5TemporalWeightedAction,
    )

_MAX_BLOCK_ROWS = 64
_MAX_SPATIAL_WIDTH = 32
_MAX_ORDERED_SPATIAL_WIDTH = 64
# 5**8 is the last whole row with a six-column settled action.
_SETTLED_SPATIAL_END = 8
_SPATIAL_DIGIT_BITS = 24
_PACKED_ORDERED_MIN_WIDTH = 18

# Include the immutable native bank and bounded temporary endpoint tuples.
_PREFIX_INDEX_WORDS = (getsizeof(b"") + 32 * 17 + 7) // 8 + 32
_CLIP_LETTERS = 16


# The replaced action and its replacement can coexist during publication.
_CLIP_WORDS = _row_prefix_words(2, _CLIP_LETTERS) + 2 * (
    (getsizeof((0, 0, 0, ())) + 3 * getsizeof(0) + 7) // 8
)


@dataclass(frozen=True, slots=True)
class Pow5OrderedBlock:
    """A source-issued chronological product with exact prefix access."""

    _owner: Pow5OrderedBlockSource
    _epoch: int

    @property
    def coefficient_count(self) -> int:
        return self._owner.checked_count(self, self._epoch)

    @property
    def product(self) -> Matrix2:
        return self._owner.checked_product(self, self._epoch)

    def prefix(self, length: int) -> Matrix2:
        """Return the first length coefficients in physical order."""
        return self.segment(0, length)

    def segment(self, start: int, length: int) -> Matrix2:
        """Return a source-authenticated interval in physical order."""
        return self._owner.checked_segment(self, self._epoch, start, length)

    def context_source(self) -> tuple[Pow5OrderedBlockSource, int]:
        """Return the issuer and epoch of this admitted block."""
        self._owner.authenticate_block(self, self._epoch)
        return self._owner, self._epoch

    def context_reservation(self) -> LedgerReservation:
        """Charge an ordered context action to the authenticated source."""
        return self._owner.context_reservation(self, self._epoch)

    def context_action(
        self, slices: tuple[tuple[int, int], ...], context: tuple[int, ...]
    ) -> Pow5ContextAction:
        """Issue a contextual mod-25 action over ordered source intervals."""
        from number_compiler.sequences.antihydra.mahler_cf_context_action import (
            issue_context_action,
        )

        return issue_context_action(self, slices, context)

    def temporal_weighted_action(self) -> Pow5TemporalWeightedAction:
        """Issue the bounded temporal prefix action of this single source row."""
        from number_compiler.sequences.antihydra.mahler_cf_temporal_weight import (
            issue_temporal_weighted_action,
        )

        return issue_temporal_weighted_action(self)


class Pow5OrderedBlockSource(Pow5DigitReceiver):
    """Publish bounded ordered actions from one canonical ×5 source."""

    _geometric_rows = staticmethod(_geometric_rows)

    def __init__(
        self,
        ledger: ResourceLedger,
        *,
        shared_cache: bool = True,
        spatial: bool = False,
        reciprocal: bool = False,
    ) -> None:
        if (
            type(ledger) is not ResourceLedger
            or type(shared_cache) is not bool
            or type(spatial) is not bool
            or type(reciprocal) is not bool
            or spatial
            and reciprocal
        ):
            raise TypeError(
                "ordered CF source requires a ledger and Boolean cache policy"
            )
        self.ledger = ledger
        self.shared_cache = shared_cache
        self._ordered_macro_enabled = (
            os.environ.get("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO") == "1"
        )
        self._reciprocal = reciprocal
        self._tile: ReciprocalTile | None = None
        self._macro: OrderedSpatialBand | None = None
        self._macro_binding: tuple[object, ...] | None = None
        self._tile_binding: tuple[object, ...] | None = None
        self._owner = ledger.register(
            f"mahler-cf-ordered-{ledger.owner_count}", "ordered-cf-source"
        )
        self._exponent: int = 0
        self._value: int = 1
        self._offset = 0
        self._width = 1
        self._threshold = 10
        self._source_binding: tuple[int, int, int, int, int] | None = (1, 0, 0, 1, 10)
        self._epoch = 0
        self._closed = False
        self._block: Pow5OrderedBlock | None = None
        self._clip: (
            tuple[int, int, int, MatrixEntries, tuple[int, bool] | None] | None
        ) = None
        self._arenas: tuple[LedgerSLPArena, LedgerSLPArena] | None = None
        if not spatial and not reciprocal:
            prefix = f"mahler-cf-block-{ledger.owner_count}"
            first = LedgerSLPArena(ledger, prefix + "-a", "ordered-cf")
            with cleanup_on_error(first.dispose):
                second = LedgerSLPArena(ledger, prefix + "-b", "ordered-cf")
            self._arenas = (first, second)
        self._active = 0
        self._root = 0
        self._values: OwnedMemo[int, Matrix2] | None = None
        if self._arenas is not None:
            self._values = OwnedMemo(
                ledger,
                ledger.register(
                    f"mahler-cf-products-{ledger.owner_count}", "ordered-cf-products"
                ),
            )
        self._arena_binding: tuple[LedgerSLPArena, int, int, SLPNode] | None = None
        self._reservation: LedgerReservation | None = None
        self._pending_reservation: LedgerReservation | None = None
        self._spatial_trace: Pow5SpatialTrace | None = None
        self._spatial_value = False
        self._word: bytes | tuple[PackedPow5Row, ...] | None = None
        self._word_binding: (
            tuple[bytes | tuple[PackedPow5Row, ...], int, MatrixEntries] | None
        ) = None
        self._word_product: Matrix2 | None = None
        if spatial:
            from number_compiler.arithmetic.automata.carry_spacetime_trace import (
                Pow5SpatialTrace,
            )

            with cleanup_on_error(self.close):
                self._spatial_trace = Pow5SpatialTrace(
                    ledger,
                    shared_cache=shared_cache,
                    ordered_cache=os.environ.get(
                        "NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO"
                    )
                    == "1",
                )

    def __enter__(self) -> Self:
        if self._closed:
            raise RuntimeError("ordered CF source is closed")
        return self

    def __exit__(
        self,
        _exc_type: type[BaseException] | None,
        _exc: BaseException | None,
        _traceback: TracebackType | None,
    ) -> None:
        self.close()

    def close(self) -> None:
        self._closed = True
        self._block = None
        self._clip = None
        self._arena_binding = None
        self._value = 0
        self._word = None
        self._word_binding = None
        self._word_product = None
        self._tile = None
        self._tile_binding = None
        self._macro = None
        self._macro_binding = None
        self._source_binding = None
        arenas = self._arenas
        cleanups = [] if arenas is None else [arenas[0].dispose, arenas[1].dispose]
        if self._values is not None:
            cleanups.append(self._values.dispose)
        if self._spatial_trace is not None:
            cleanups.append(self._spatial_trace.close)
        if self._reservation is not None:
            cleanups.append(self._reservation.close)
        if self._pending_reservation is not None:
            cleanups.append(self._pending_reservation.close)
        cleanup_all(cleanups)
        self._reservation = None
        self._pending_reservation = None

    def authenticate_block(self, block: Pow5OrderedBlock, epoch: int) -> None:
        """Verify the current source, geometry and epoch for an ordered block."""
        if self._closed:
            raise RuntimeError("ordered CF source is closed")
        if block is not self._block or epoch != self._epoch:
            raise ValueError("ordered CF block is stale or foreign")
        if self._word is not None or self._word_binding is not None:
            word_binding = self._word_binding
            if (
                word_binding is None
                or self._word is not word_binding[0]
                or self._word_product is None
                or self._word_product.entries != word_binding[2]
                or self._word_product.modulus is not None
                or (
                    self._value,
                    self._exponent,
                    self._offset,
                    self._width,
                    self._threshold,
                )
                != self._source_binding
            ):
                raise ValueError("ordered CF word source binding changed")
        if self._arena_binding is not None:
            arena, generation, root, root_node = self._arena_binding
            if (
                self._arenas is None
                or self._arenas[self._active] is not arena
                or self._root != root
                or arena.node_id_generation != generation
                or arena.node_storage_poisoned
                or not 0 <= root < len(arena.nodes)
                or arena.nodes[root] is not root_node
            ):
                raise ValueError("ordered CF block source arena is stale")
        if self._macro is not None or self._macro_binding is not None:
            macro = self._macro
            if (
                macro is None
                or self._macro_binding is None
                or macro is not self._macro_binding[0]
                or macro.root is not self._macro_binding[1]
                or macro.cache is not self._macro_binding[-1]
                or self._macro_binding != self._macro_snapshot(macro)
            ):
                raise ValueError("ordered spatial macro source binding changed")
        if self._tile is not None or self._tile_binding is not None or self._reciprocal:
            tile = self._tile
            binding = self._tile_binding
            if (
                tile is None
                or binding is None
                or tile is not binding[0]
                or not tile.sealed
                or self._reciprocal_snapshot(tile) != binding
            ):
                raise ValueError("reciprocal CF block source binding changed")

    def context_reservation(
        self, block: Pow5OrderedBlock, epoch: int
    ) -> LedgerReservation:
        self.authenticate_block(block, epoch)
        return LedgerReservation(self.ledger, self._owner)

    def checked_count(self, block: Pow5OrderedBlock, epoch: int) -> int:
        self.authenticate_block(block, epoch)
        if self._macro is not None:
            return self._macro.length
        if self._tile is not None:
            return self._tile.length
        if self._word_binding is not None:
            return self._word_binding[1]
        assert self._arenas is not None
        return self._arenas[self._active].nodes[self._root].length

    def checked_product(self, block: Pow5OrderedBlock, epoch: int) -> Matrix2:
        self.authenticate_block(block, epoch)
        if self._macro is not None:
            return self._macro.product
        if self._tile is not None:
            return self._tile.product
        if self._word_product is not None:
            return self._word_product
        assert self._values is not None
        return self._values[self._root]

    def checked_segment(
        self, block: Pow5OrderedBlock, epoch: int, start: int, length: int
    ) -> Matrix2:
        count = self.checked_count(block, epoch)
        require_integer(start, "ordered block segment start", 0, count)
        require_integer(length, "ordered block segment length", 0, count - start)
        if self._macro is not None:
            return self._macro.segment(start, length)
        if self._tile is not None:
            if (
                start == 0
                and length == count
                and self._tile.retained_product is not None
            ):
                return self._tile.retained_product
            if (
                self._reciprocal
                and not self._tile.defer_product
                and self.shared_cache
                and 0 < length <= _CLIP_LETTERS
            ):
                return self._reciprocal_clip(self._tile, epoch, start, length)
            return self._tile.segment(start, length)
        if self._word is not None:
            if start == 0 and length == count:
                assert self._word_product is not None
                return self._word_product
            if isinstance(self._word, bytes):
                return ordered_decimal_continuant(self._word[start : start + length])
            return packed_pow5_segment(self._word, start, length)
        assert self._arenas is not None
        assert self._values is not None
        arena = self._arenas[self._active]
        if length == 0:
            return Matrix2.identity()
        if start == 0 and length == count:
            return self._values[self._root]
        values: MutableMapping[int, Matrix2] = self._values if self.shared_cache else {}

        def full_value(node: int, _reverse: bool) -> Matrix2:
            value = values.get(node)
            if value is None:
                # Bypass can rebuild the selected subtrees in this call.
                # The remainder of the root has no authority on this cut.
                values.update(self._compile(arena, node))
                value = values[node]
            return value

        return fold_slp_interval(
            arena,
            self._root,
            start,
            start + length,
            identity=Matrix2.identity(),
            length=lambda node: arena.nodes[node].length,
            full_value=full_value,
            compose=lambda left, right: left.multiply(right),
            repeat=lambda value, count: value if count == 1 else value.power(count),
        )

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
                reservation.reserve(nodes=_CLIP_WORDS)
            except BlockContextBudgetExceeded:
                return tile.segment(start, length)
        rollback = (
            cleanup_on_error(lambda: reservation.release(nodes=_CLIP_WORDS))
            if previous is None
            else nullcontext()
        )
        extra_charge = False

        def release_extra() -> None:
            if extra_charge:
                reservation.release(nodes=_CLIP_WORDS)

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
                            reservation.reserve(nodes=_CLIP_WORDS)
                        except BlockContextBudgetExceeded:
                            pass
                        else:
                            extra_charge = True
                            key = tile.packed_reversal_clip(start, length)
                            if key is None:
                                reservation.release(nodes=_CLIP_WORDS)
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
                    reservation.release(nodes=_CLIP_WORDS)
                # Keep immutable entries; returned Matrix2 objects cannot retarget it.
                self._clip = (epoch, start, length, result.entries, key)
        return result

    @staticmethod
    def _compile(arena: LedgerSLPArena, root: int) -> dict[int, Matrix2]:
        return fold_slp_dag(
            arena,
            root,
            empty_value=Matrix2.identity(),
            terminal_value=lambda digit: Matrix2.digit(digit + 1),
            concatenate=lambda left, right: left.multiply(right),
            repeat=lambda action, count: action.power(count),
        )

    @contextmanager
    def _reserve_candidate(
        self, node_bound: int, *, entry_bound: int = 0
    ) -> Generator[LedgerReservation, None, None]:
        reservation = LedgerReservation(self.ledger, self._owner)
        self._pending_reservation = reservation

        def rollback() -> None:
            try:
                reservation.close()
            except BaseException:
                self._closed = True
                self._block = None
                raise
            self._pending_reservation = None

        with cleanup_on_error(rollback):
            try:
                reservation.reserve(nodes=node_bound, entries=entry_bound)
            except BlockContextBudgetExceeded:
                if self._clip is None:
                    raise
                # Optional reuse may not crowd out an exact successor block.
                active = self._reservation
                assert active is not None
                clip_words = _CLIP_WORDS * (1 + int(self._clip[4] is not None))
                with cleanup_on_error(self.close):
                    self._clip = None
                    active.release(nodes=clip_words)
                reservation.reserve(nodes=node_bound, entries=entry_bound)
            yield reservation

    def _next_reciprocal(
        self,
        max_rows: int,
        max_coefficients: int,
        prefix_limit: int | None = None,
    ) -> Pow5OrderedBlock:
        from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
            ReciprocalTile,
            native_prefix_available,
            reciprocal_indexed_columns,
        )

        if (
            type(self._value) is not int
            or type(self._exponent) is not int
            or type(self._offset) is not int
            or (self._value, self._exponent, self._offset, self._width, self._threshold)
            != self._source_binding
        ):
            raise ValueError("reciprocal CF source cursor binding changed")
        first = self._exponent if self._offset else self._exponent + 1
        source = self._value
        if self._spatial_trace is not None:
            if self._spatial_value or source != 5**self._exponent:
                raise ValueError("settled spatial source cursor binding changed")
            rows = min(max_rows, 5, _SETTLED_SPATIAL_END + 1 - first)
            estimated = min(
                max_coefficients, max_rows * (self._exponent + max_rows + 1)
            )
            bits = 4 * (self._exponent + max_rows + 1) * max_rows
            node_bound = 128 + estimated + 8 * (bits + 63) // 64
        else:
            rows = min(max_rows, 4, _MAX_EXPONENT - first + 1)
            estimated = min(max_coefficients, rows * (first + rows + 1))
            bits = 4 * (first + rows) + 64 * estimated
            node_bound = 128 + 8 * ((bits + 63) // 64)

        # Predict only a complete two-row window near the measured width.
        # Capped ledgers retain their existing admission and optional fallback.
        staged_index = (
            prefix_limit is None
            and self.ledger.max_nodes is None
            and self._offset == 0
            and max_rows == 2
            and 26 <= self._width <= 32
            and max_coefficients >= 2 * (self._width + 2)
            and native_prefix_available()
        )
        if staged_index:
            node_bound += _PREFIX_INDEX_WORDS
        with self._reserve_candidate(node_bound) as reservation:
            start = self._offset
            quotient = source if start else 5 * source
            value = quotient
            width = self._width
            threshold = self._threshold
            if value >= threshold:
                width += 1
                threshold *= 10
            widths, length, offset = _reciprocal_window(
                quotient, width, threshold, start, rows, max_coefficients
            )
            ticks = len(widths) - 1
            last = first + ticks
            value = quotient * (1, 5, 25, 125, 625)[ticks] if ticks else quotient
            threshold *= 10 ** (widths[-1] - width)
            width = widths[-1]
            deferred = prefix_limit is not None and prefix_limit < length
            index_last = (
                not deferred
                and len(widths) == 2
                and reciprocal_indexed_columns(widths[-1]) > 0
                and length == sum(widths) - start
                and (staged_index or native_prefix_available())
            )
            if staged_index and not index_last:
                reservation.release(nodes=_PREFIX_INDEX_WORDS)
            elif index_last and not staged_index:
                try:
                    reservation.reserve(nodes=_PREFIX_INDEX_WORDS)
                except BlockContextBudgetExceeded:
                    index_last = False
            retain_rows = (
                not deferred
                and len(widths) >= 3
                and start == 0
                and length == sum(widths)
                and 19 <= widths[0] <= widths[-1] <= 32
                and native_prefix_available()
            )
            if retain_rows:
                try:
                    reservation.reserve(nodes=_row_prefix_words(len(widths), length))
                except BlockContextBudgetExceeded:
                    retain_rows = False
            tile = ReciprocalTile(
                quotient,
                widths,
                start,
                length,
                first,
                index_last,
                retain_rows,
                defer_product=deferred,
            )
            spatial_value = (
                self._spatial_trace is not None
                and last == _SETTLED_SPATIAL_END
                and offset == 0
            )
            stored_value = _pack_settled_decimal(value) if spatial_value else value
            block = self._publish_reciprocal(
                tile,
                reservation,
                (stored_value, last, offset, width, threshold),
                spatial_value=spatial_value,
            )
        return block

    @staticmethod
    def _macro_snapshot(macro: OrderedSpatialBand) -> tuple[object, ...]:
        return (
            macro,
            macro.root,
            macro.root.key,
            macro.root.rows,
            macro.widths,
            macro.entries,
            macro.endpoint,
            macro.cache,
        )

    def _next_spatial_macro(self, width: int, span: int) -> Pow5OrderedBlock:
        """Issue the whole ordered band before opening physical coefficient rows."""
        from number_compiler.arithmetic.automata.ordered_spatial_band import (
            candidate_words,
        )

        if self._spatial_trace is None or not self._spatial_value or self._offset:
            raise ValueError("ordered spatial macro requires a complete packed inlet")
        if (
            self._value,
            self._exponent,
            self._offset,
            self._width,
            self._threshold,
        ) != self._source_binding:
            raise ValueError("spatial macro source cursor binding changed")
        with self._reserve_candidate(
            candidate_words(width, span), entry_bound=16
        ) as reservation:
            macro = self._spatial_trace.issue_ordered(
                self._value, width, span, self._macro
            )
            block = Pow5OrderedBlock(self, self._epoch + 1)

            def revoke() -> None:
                self._closed = True
                self._block = None
                self._macro = None
                self._macro_binding = None
                self._source_binding = None
                self._value = 0

            with cleanup_on_error(revoke):
                self._block = None
                self._clip = None
                if self._reservation is not None:
                    self._reservation.close()
                self._reservation = reservation
                self._pending_reservation = None
                self._tile = None
                self._tile_binding = None
                self._word = None
                self._word_binding = None
                self._word_product = None
                self._macro = macro
                self._macro_binding = self._macro_snapshot(macro)
                self._value = macro.endpoint
                self._exponent += span
                self._width = macro.widths[-1]
                self._threshold = 10**self._width
                self._source_binding = (
                    self._value,
                    self._exponent,
                    0,
                    self._width,
                    self._threshold,
                )
                self._epoch += 1
                self._block = block
        return block

    def next_block(
        self,
        max_rows: int,
        max_coefficients: int,
        *,
        prefix_limit: int | None = None,
    ) -> Pow5OrderedBlock:
        """Issue a bounded block, preserving the prior source on admission failure.

        A reciprocal prefix limit defers the full product when the admitted
        geometry extends beyond the current demand. Only requested segments
        are then folded. The block epoch still owns the complete geometry.
        """
        if self._closed:
            raise RuntimeError("ordered CF source is closed")
        if self._block is not None and (
            self._arena_binding is not None
            or self._macro is not None
            or self._macro_binding is not None
            or self._word is not None
            or self._word_binding is not None
            or (self._tile is not None and self._tile.defer_product)
        ):
            self.authenticate_block(self._block, self._epoch)
        require_integer(max_rows, "ordered block row bound", 1, _MAX_BLOCK_ROWS)
        require_integer(max_coefficients, "ordered coefficient bound", 1, 100000)
        if self._exponent >= _MAX_EXPONENT and self._offset == 0:
            raise StopIteration("power-of-five source exponent exceeds 4096")

        if prefix_limit is not None:
            require_integer(prefix_limit, "ordered prefix demand", 1, max_coefficients)
            if not self._reciprocal:
                raise ValueError("prefix windows require reciprocal source")
        if self._reciprocal:
            return self._next_reciprocal(max_rows, max_coefficients, prefix_limit)
        if self._spatial_trace is not None and (
            self._exponent < _SETTLED_SPATIAL_END
            or self._offset
            and self._exponent == _SETTLED_SPATIAL_END
        ):
            return self._next_reciprocal(max_rows, max_coefficients)

        if self._spatial_value and (
            type(self._value) is not int
            or type(self._exponent) is not int
            or (self._value, self._exponent, self._offset, self._width, self._threshold)
            != self._source_binding
        ):
            raise ValueError("packed CF source cursor binding changed")

        if (
            self._ordered_macro_enabled
            and self._spatial_trace is not None
            and self._spatial_value
            and not self._offset
        ):
            width = (
                self._value.bit_length() + _SPATIAL_DIGIT_BITS - 1
            ) // _SPATIAL_DIGIT_BITS
            if 1 <= width <= _MAX_ORDERED_SPATIAL_WIDTH:
                span = min(max_rows, 4, _MAX_EXPONENT - self._exponent)
                if max_coefficients < span * (width + span):
                    span = max(1, min(span, max_coefficients // (width + span)))
                complete_rows = max_coefficients >= span * (width + span)
                # Only a previous macro owns a complete packed wide inlet.
                wide_successor = width > _MAX_SPATIAL_WIDTH and self._macro is not None
                cold_entry = 26 <= width <= _MAX_SPATIAL_WIDTH and span >= 2
                if complete_rows and (wide_successor or cold_entry):
                    self._spatial_trace.require_open()
                reusable = (
                    complete_rows
                    and not (wide_successor or cold_entry)
                    and self._spatial_trace.has_ordered_hit(
                        self._value, width, span, self._macro
                    )
                )
                if complete_rows and (reusable or wide_successor or cold_entry):
                    from number_compiler.arithmetic.automata.ordered_spatial_band import (
                        candidate_words,
                    )

                    try:
                        self.ledger.check_capacity(
                            nodes=candidate_words(width, span), entries=16
                        )
                    except BlockContextBudgetExceeded:
                        pass
                    else:
                        return self._next_spatial_macro(width, span)

        # The same reservation covers the packed lanes, content-action map,
        # and the transient interval traversal for any prefix of this block.
        estimated = min(max_coefficients, max_rows * (self._exponent + max_rows + 1))
        bits = 4 * (self._exponent + max_rows + 1) * max_rows
        arenas = self._arenas
        if arenas is None:
            # Reserve one 64-bit unit per coefficient for the staged byte
            # word, a selected slice, and the simultaneous continuant limbs.
            # Each positive digit action grows an entry by a factor at most 11.
            node_bound = 128 + estimated
        else:
            node_bound = 128 + 12 * estimated
            node_bound += 2 * estimated * estimated.bit_length() // 64
        node_bound += 8 * (bits + 63) // 64

        with self._reserve_candidate(node_bound) as reservation:
            spare = 1 - self._active
            arena = arenas[spare] if arenas is not None else None

            def rollback_candidate() -> None:
                if arena is None:
                    return
                try:
                    arena.rollback_unpublished_suffix(1)
                except BaseException:
                    self._closed = True
                    self._block = None
                    raise

            with cleanup_on_error(rollback_candidate):
                value = self._value
                exponent = self._exponent
                offset = self._offset
                remaining = max_coefficients
                slots = max_rows
                forest: list[tuple[int, int]] = []
                digit_bytes = bytearray()
                packed_rows: list[PackedPow5Row] = []
                spatial_value = self._spatial_value
                if spatial_value:
                    width = (
                        value.bit_length() + _SPATIAL_DIGIT_BITS - 1
                    ) // _SPATIAL_DIGIT_BITS
                    if width > _MAX_SPATIAL_WIDTH:
                        numeric_digits = value.to_bytes(3 * width, "big")[2::3]
                        value = 0
                        for digit in numeric_digits:
                            value = value * 10 + digit
                        spatial_value = False
                else:
                    width = radix_width(value, 10)

                def push_digit(digit: int) -> None:
                    assert arena is not None
                    node = arena.terminal(digit)
                    level = 0
                    while forest and forest[-1][0] == level:
                        _, left = forest.pop()
                        node = arena.concat(left, node)
                        level += 1
                    forest.append((level, node))

                packed_mode = spatial_value and width >= _PACKED_ORDERED_MIN_WIDTH
                if packed_mode:
                    # At most four row descriptors plus the working interval
                    # and entries coexist; the prior reservation covers the
                    # original packed digit operands and their exact limbs.
                    try:
                        reservation.reserve(nodes=128)
                    except BlockContextBudgetExceeded:
                        packed_mode = False

                def emit(
                    row: int, start: int, count: int, width: int, physical_exponent: int
                ) -> None:
                    if packed_mode:
                        packed_rows.append(
                            (row, width, start, count, physical_exponent)
                        )
                        return
                    if spatial_value:
                        if count < width:
                            row >>= _SPATIAL_DIGIT_BITS * (width - start - count)
                            row &= (1 << (_SPATIAL_DIGIT_BITS * count)) - 1
                        digits = row.to_bytes(3 * count, "big")[2::3]
                        digit_bytes.extend(digits)
                        return
                    place = 10 ** (width - start - 1)
                    row %= 10 ** (width - start)
                    for _ in range(count):
                        digit, row = divmod(row, place)
                        if arena is None:
                            digit_bytes.append(digit)
                        else:
                            push_digit(digit)
                        place //= 10

                if offset:
                    size = min(width - offset, remaining)
                    emit(value, offset, size, width, exponent)
                    remaining -= size
                    slots -= 1
                    offset += size
                    if offset == width:
                        offset = 0

                if remaining and slots and offset == 0 and exponent < _MAX_EXPONENT:
                    rows = min(slots, _MAX_EXPONENT - exponent)
                    if spatial_value:
                        rows = min(rows, 4)
                    # Each lane is at most one decimal digit wider per tick.
                    lane_width = width + rows
                    if remaining < rows * lane_width:
                        rows = max(1, min(rows, remaining // lane_width))
                        lane_width = width + rows
                    outputs: Iterable[tuple[int, int]]
                    if spatial_value:
                        assert self._spatial_trace is not None
                        outputs = self._spatial_trace.issue(value, width, rows)
                    else:
                        outputs = self._geometric_rows(value, rows, lane_width)
                    for lane, width in outputs:
                        size = min(width, remaining)
                        emit(lane, 0, size, width, exponent + 1)
                        remaining -= size
                        exponent += 1
                        value = lane
                        offset = 0 if size == width else size
                        if remaining == 0:
                            break

                if not forest and not digit_bytes and not packed_rows:
                    raise StopIteration("power-of-five source exponent exceeds 4096")
                word: bytes | tuple[PackedPow5Row, ...] | None = None
                word_product = None
                word_binding = None
                values: dict[int, Matrix2] = {}
                if arena is None:
                    root = 0
                    if packed_rows:
                        word = tuple(packed_rows)
                        extent = max_coefficients - remaining
                        word_product = packed_pow5_segment(word, 0, extent)
                    else:
                        word = bytes(digit_bytes)
                        extent = len(word)
                        word_product = ordered_decimal_continuant(word)
                    word_binding = (word, extent, word_product.entries)
                else:
                    _, root = forest[0]
                    for _, node in forest[1:]:
                        root = arena.concat(root, node)
                    values = self._compile(arena, root)
                block = Pow5OrderedBlock(self, self._epoch + 1)
                old_arena, old_reservation = (
                    arenas[self._active] if arenas is not None else None,
                    self._reservation,
                )

                def revoke_failed_publication() -> None:
                    self._closed = True
                    self._block = None
                    self._word = None
                    self._word_binding = None
                    self._word_product = None
                    if self._values is not None:
                        self._values.clear()
                    self._arena_binding = None
                    self._value = 0

                with cleanup_on_error(revoke_failed_publication):
                    self._block = None
                    if self._values is not None:
                        self._values.clear()
                    if old_reservation is not None:
                        if old_arena is None:
                            old_reservation.close()
                        else:
                            cleanup_all(
                                (
                                    lambda: old_arena.rollback_unpublished_suffix(1),
                                    old_reservation.close,
                                )
                            )
                    self._active = spare
                    self._reservation = reservation
                    self._root = root
                    self._arena_binding = (
                        None
                        if arena is None
                        else (arena, arena.node_id_generation, root, arena.nodes[root])
                    )
                    if self._values is not None:
                        if self.shared_cache:
                            self._values.update(values)
                        else:
                            self._values[root] = values[root]
                    self._tile = None
                    self._tile_binding = None
                    self._macro = None
                    self._macro_binding = None
                    self._word = word
                    self._word_binding = word_binding
                    self._word_product = word_product
                    self._block = block
                    self._exponent = exponent
                    self._value = value
                    self._spatial_value = spatial_value
                    self._offset = offset
                    if word is not None:
                        self._width = width
                        self._source_binding = (
                            value,
                            exponent,
                            offset,
                            width,
                            self._threshold,
                        )
                    self._epoch += 1
                    self._pending_reservation = None
        return block
