"""Native 16-digit reads through an admitted Comma source owner."""

from __future__ import annotations

from os import environ
from sys import maxsize
from types import ModuleType
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.metric_keys import comma as comma_keys
from number_compiler.sequences.comma.compressed_index_source import GrammarEntryCut
from number_compiler.sequences.comma.decimal_collar import DecimalCollar
from number_compiler.sequences.comma.entry_decimal import EntryOffsetCut
from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut

if TYPE_CHECKING:
    from number_compiler.sequences.comma.cycle_entry_readout import CycleEntryCut
    from number_compiler.sequences.comma.rankfree_query_owner import DecimalView

_AFFINE_TILE_CAPACITY = 32


_ZERO_WORD = (0,) * 16
_NINE_WORD = (9,) * 16


def unpack_decimal_word(word: int) -> tuple[int, ...]:
    if word == 0:
        return _ZERO_WORD
    if word == 0x9999999999999999:
        return _NINE_WORD
    return tuple((word >> (4 * offset)) & 15 for offset in range(16))


class NativeTileScratchRefusal(BlockContextBudgetExceeded):
    """An optional tile scratch allocation did not fit its owner's limit."""


def native_decimal_kernel() -> ModuleType | None:
    if environ.get("NUMBER_COMPILER_ENABLE_NATIVE_COMMA") != "1":
        return None
    from number_compiler.kernels import native_comma_decimal_module

    return native_comma_decimal_module()


class NativeTileReceiver:
    """Native tile operations on the existing source owner and reservation."""

    ledger: ResourceLedger
    _affine_tiles: OwnedMemo[int, int] | None
    _decimal_reservation: LedgerReservation | None

    def _charge(self, amount: int = 1) -> None:
        raise NotImplementedError

    def _charge_bits(self, bits: int) -> None:
        raise NotImplementedError

    def _validate_decimal_cut(self) -> None:
        raise NotImplementedError

    def _affine_word(
        self,
        view: EntryOffsetCut | RationalEntryCut | CycleEntryCut,
        start: int,
        count: int,
    ) -> tuple[int, ...]:
        raise NotImplementedError

    def _native_decimal_word(
        self, view: DecimalView, start: int, kernel: ModuleType
    ) -> int:
        """Receive one aligned word while retaining its source lease and budget."""
        if isinstance(view, GrammarEntryCut):
            raise ValueError("grammar entries use the guarded scalar receiver")
        width = view.width if isinstance(view, DecimalCollar) else view.exponent + 1
        if start >= width:
            return 0
        tiles = self._affine_tiles
        if tiles is None:
            owner = self.ledger.register(
                "comma-affine-decimal-tiles", "comma_decimal_tiles"
            )
            tiles = self._affine_tiles = OwnedMemo(self.ledger, owner)
        cached = tiles.get(start)
        if cached is not None:
            self.ledger.bump(comma_keys.COMMA_DECIMAL_NATIVE_TILE_HITS)
            return cached
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("comma decimal tile has no reservation")
        if isinstance(view, DecimalCollar):
            run_start = len(view.low)
            run_end = run_start + view.run_length
            if run_start <= start and start + 16 <= min(run_end, width):
                self._charge(1)
                self.ledger.bump(comma_keys.COMMA_DECIMAL_NATIVE_RUN_WORDS)
                return 0x9999999999999999 if view.run_digit else 0
            if max(view.run_length, view.width, start) > maxsize:
                self._charge(1)
                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                return view.packed16(start)
            try:
                reservation.reserve(nodes=32)
            except BlockContextBudgetExceeded:
                self._charge(1)
                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                return view.packed16(start)
            try:
                self._charge(1)
                word = kernel.pack_collar(
                    bytes(view.low),
                    view.run_digit,
                    view.run_length,
                    bytes(view.high),
                    view.width,
                    start,
                )
            finally:
                reservation.release(nodes=32)
        else:
            if not hasattr(view, "packed_value"):
                # Older installed receipts keep their exact scalar path.
                return sum(
                    digit << (4 * index)
                    for index, digit in enumerate(self._affine_word(view, start, 16))
                )
            bits = (
                view.cut.bit_length()
                if isinstance(view, EntryOffsetCut)
                else view.operand_bits
                if isinstance(view, RationalEntryCut)
                else view.offset.coefficient.bit_length()
                + view.offset.exponent.bit_length()
                + abs(view.offset.collar).bit_length()
                + view.multiplier.bit_length()
            )
            nodes = 24 + 4 * ((bits + 63) // 64)
            try:
                reservation.reserve(nodes=nodes)
            except BlockContextBudgetExceeded as error:
                raise NativeTileScratchRefusal(str(error)) from error
            try:
                if isinstance(view, RationalEntryCut):
                    packed_value = view.packed_value
                    value, count = packed_value(
                        start,
                        16,
                        charge_work=self._charge,
                        charge_bits=self._charge_bits,
                        report=self.ledger.bump,
                    )
                else:
                    value, count = view.packed_value(
                        start,
                        16,
                        charge_work=self._charge,
                        charge_bits=self._charge_bits,
                    )
                word = kernel.pack_value(value, count)
            finally:
                reservation.release(nodes=nodes)
        self.ledger.bump(comma_keys.COMMA_DECIMAL_NATIVE_TILE_BUILDS)
        self._validate_decimal_cut()
        if type(word) is not int or not 0 <= word < 1 << 64:
            raise ValueError("native decimal tile returned an invalid word")
        if len(tiles) < _AFFINE_TILE_CAPACITY:
            try:
                tiles[start] = word
            except BlockContextBudgetExceeded:
                pass
        return word

    def _native_decimal_band(
        self,
        view: DecimalView,
        start: int,
        count: int,
        kernel: ModuleType,
    ) -> tuple[int, ...]:
        position = start
        remaining = count
        words: list[int] = []
        while remaining:
            word_start = position - position % 16
            offset = position - word_start
            take = min(remaining, 16 - offset)
            packed = self._native_decimal_word(view, word_start, kernel)
            if count == 1:
                return ((packed >> (4 * offset)) & 15,)
            if remaining <= 16 and take < remaining:
                following = self._native_decimal_word(view, word_start + 16, kernel)
                packed = (
                    (packed >> (4 * offset)) | (following << (4 * (16 - offset)))
                ) & 0xFFFFFFFFFFFFFFFF
                received = cast("tuple[int, ...]", kernel.unpack_word(packed))
                words.extend(received[:remaining])
                break
            received = cast("tuple[int, ...]", kernel.unpack_word(packed))
            words.extend(received[offset : offset + take])
            position += take
            remaining -= take
        return tuple(words)
