"""Source-bound issuance and coordinate seals for Comma grammar entries."""

from __future__ import annotations

from typing import TYPE_CHECKING, Self

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import comma as comma_keys
from number_compiler.sequences.comma.compressed_index_source import (
    GrammarEntryCut,
    GrammarIndexQuery,
)
from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
)
from number_compiler.sequences.comma.decimal_collar import DecimalCollar
from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    SignedSourceCut,
)

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.slp import SLPArena
    from number_compiler.sequences.comma.rankfree_query_owner import DecimalView
    from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease

_COLLAR_BITS = 256


def decimal_coordinates(
    receipt: DecimalSourceCut | DecimalCollar | CycleEntryCut | GrammarEntryCut,
) -> tuple[object, ...]:
    if isinstance(receipt, DecimalCollar):
        return (
            receipt.low,
            receipt.run_digit,
            receipt.run_length,
            receipt.high,
            receipt.width,
        )
    if isinstance(receipt, SignedSourceCut):
        return receipt.coefficient, receipt.exponent, receipt.correction
    if isinstance(receipt, GrammarEntryCut):
        return receipt.coordinates()
    if isinstance(receipt, CycleEntryCut):
        return receipt.source_coordinates()
    if isinstance(receipt, RationalEntryCut):
        return (
            receipt.index,
            receipt.coefficient,
            receipt.exponent,
            receipt.multiplier,
            receipt.beta,
            receipt.numerator,
            receipt.offset,
            receipt.denominator,
        )
    return (
        receipt.coefficient,
        receipt.exponent,
        receipt.multiplier,
        receipt.cut,
        receipt.beta,
    )


class GrammarEntryIssuer:
    """Term-owned issuance methods for source-qualified Entry cuts."""

    ledger: ResourceLedger
    _lease: SourceCycleLease | None
    _grammar_query: GrammarIndexQuery | None
    _cycle_entry: bool
    _decimal_reservation: LedgerReservation | None
    _decimal_cut: DecimalSourceCut | CycleEntryCut | GrammarEntryCut | None
    _decimal_view: DecimalView | None
    _decimal_authority: tuple[object, ...] | None
    _index: int

    def require_certified_public_prefix(self) -> None:
        raise NotImplementedError

    def _charge(self, amount: int = 1) -> None:
        raise NotImplementedError

    def _charge_bits(self, bits: int) -> None:
        raise NotImplementedError

    def close(self) -> None:
        raise NotImplementedError

    def issue_grammar(self, arena: SLPArena, root: int) -> Self:
        try:
            self.require_certified_public_prefix()
            lease = self._lease
            if lease is None:
                raise PermissionError("compressed index lost its source admission")
            query = GrammarIndexQuery(
                arena, root, self.ledger, self._charge, self._charge_bits
            )
            self._grammar_query = query
            self._cycle_entry = True  # no literal index/endpoint fallback
            reservation = LedgerReservation(
                self.ledger,
                self.ledger.register("comma-decimal-cut", "comma_decimal_cut"),
            )
            self._decimal_reservation = reservation
            reservation.reserve(entries=1, nodes=64)
            cut = lease.grammar_cut(
                query, charge_work=self._charge, charge_bits=self._charge_bits
            )
            view: DecimalView
            if isinstance(cut, GrammarEntryCut):
                if cut.query is not query or cut.lease is not lease:
                    raise PermissionError("compressed index received a foreign cut")
                reservation.reserve(nodes=(cut.operand_bits + 63) // 64)
                cut.require_active()
                view = cut
            else:
                collar = DecimalCollar.create(
                    cut.coefficient,
                    cut.exponent,
                    cut.correction,
                    max_operand_bits=_COLLAR_BITS,
                )
                if collar is None:
                    raise ArithmeticError("bounded germ has no decimal collar")
                reservation.reserve(nodes=len(collar.low) + len(collar.high))
                view = collar
            lease.require_active()
            self._decimal_cut, self._decimal_view = cut, view
            self._decimal_authority = (
                lease,
                self._index,
                id(cut),
                decimal_coordinates(cut),
                id(view),
                decimal_coordinates(view),
            )
            self.ledger.bump(comma_keys.COMMA_DECIMAL_ADMISSIONS)
            return self
        except BaseException:
            self.close()
            raise

    def issue_cycle_entry(self, cycles: int, offset: ScaledEntryOffset) -> Self | None:
        try:
            self.require_certified_public_prefix()
            lease = self._lease
            if lease is None:
                raise PermissionError("comma source admission disappeared")
            reservation = LedgerReservation(
                self.ledger,
                self.ledger.register("comma-decimal-cut", "comma_decimal_cut"),
            )
            self._decimal_reservation = reservation
            reservation.reserve(entries=1, nodes=64 + (cycles.bit_length() + 63) // 64)
            issuer = lease.cycle_entry_cut
            cut = issuer(
                cycles,
                offset,
                charge_work=self._charge,
                charge_bits=self._charge_bits,
            )
            if cut is None:
                self.close()
                return None
            if type(cut) is not CycleEntryCut:
                raise PermissionError("compressed Entry issuer returned a foreign cut")
            reservation.reserve(nodes=(cut.operand_bits + 63) // 64)
            cut.require_active()
            self._decimal_cut = self._decimal_view = cut
            self._cycle_entry = True
            self._decimal_authority = (
                lease,
                self._index,
                id(cut),
                decimal_coordinates(cut),
                id(cut),
                decimal_coordinates(cut),
            )
            self.ledger.bump(comma_keys.COMMA_DECIMAL_ADMISSIONS)
            return self
        except BaseException:
            self.close()
            raise
