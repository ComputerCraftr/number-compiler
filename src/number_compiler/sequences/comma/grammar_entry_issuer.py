"""Source-bound issuance and coordinate seals for Comma grammar entries."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Self

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import comma as comma_keys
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
    from number_compiler.sequences.comma.compressed_index_source import (
        GrammarIndexQuery,
    )
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.rankfree_query_owner import DecimalView
    from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
    from number_compiler.sequences.comma.weighted_index_locator import (
        Charge,
        LocatedEntry,
    )

_COLLAR_BITS = 256


_GRAMMAR_ENTRY_ISSUER = object()


class _GrammarEntryAuthority:
    def __init__(self, issuer: object, lease: SourceCycleLease) -> None:
        if issuer is not _GRAMMAR_ENTRY_ISSUER:
            raise PermissionError("compressed absolute cut requires source issuance")
        self.lease = lease
        self.clock = lease.require_weighted_clock()
        self.coordinates: tuple[object, ...] | None = None


@dataclass(frozen=True, slots=True)
class GrammarEntryCut:
    """A located guarded Entry, with the original compressed absolute index."""

    lease: SourceCycleLease
    query: GrammarIndexQuery
    located: LocatedEntry
    _issuer: _GrammarEntryAuthority = field(repr=False, compare=False)
    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        if (
            type(self._issuer) is not _GrammarEntryAuthority
            or self._issuer.lease is not self.lease
        ):
            raise PermissionError("compressed absolute cut requires source issuance")
        coordinates = self.coordinates()
        if self._issuer.coordinates is None:
            self._issuer.coordinates = coordinates
        elif self._issuer.coordinates != coordinates:
            raise PermissionError(
                "compressed absolute cut authority has different coordinates"
            )
        object.__setattr__(self, "_seal", coordinates)

    @property
    def exponent(self) -> int:
        return self.located.exponent

    @property
    def coefficient(self) -> int:
        return self.located.sector.leading

    @property
    def operand_bits(self) -> int:
        from number_compiler.sequences.comma.weighted_index_locator import clock_words

        o = self.located.origin
        return 64 * clock_words(
            o.a,
            o.c,
            o.d,
            o.exponent,
            self.exponent,
            self.located.multiplier,
            self.located.beta,
        )

    def coordinates(self) -> tuple[object, ...]:
        o = self.located.origin
        return (
            id(self.query),
            self.query.source_binding(),
            id(self._issuer.clock),
            self.coefficient,
            self.exponent,
            o.a,
            o.c,
            o.d,
            o.exponent,
            self.located.multiplier,
            self.located.beta,
        )

    def require_active(self) -> None:
        self.lease.require_active()
        if type(self._issuer) is not _GrammarEntryAuthority:
            raise PermissionError("compressed absolute cut lost its source binding")
        if self.lease.require_weighted_clock() is not self._issuer.clock:
            raise PermissionError("compressed absolute cut lost its issued clock")
        self.query.require_active()
        if (
            self._issuer.lease is not self.lease
            or self._issuer.coordinates != self._seal
            or self._seal != self.coordinates()
        ):
            raise PermissionError("compressed absolute cut lost its source binding")

    def word(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, ...]:
        self.require_active()
        require_integer(start, "decimal digit cut", 0)
        require_integer(count, "decimal band width", 1, 16)
        charge_work(1)
        if start > self.exponent:
            return (0,) * count
        low = min(count, self.exponent - start)
        value = (
            self.query.signed_band(
                self.located.origin,
                self.located.multiplier,
                self.located.beta,
                start,
                low,
            )
            if low
            else 0
        )
        if low < count:
            value += self.coefficient * 10**low
        self.require_active()
        return digits_lsd(value, 10, count)


def locate_grammar_cut(
    lease: SourceCycleLease,
    query: GrammarIndexQuery,
    source: IndexedSourceCycle,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> GrammarEntryCut | SignedSourceCut:
    """Issue a grammar cut only from the receiver's authenticated source."""
    from number_compiler.sequences.comma.weighted_index_locator import (
        ORIGIN_INDEX,
        LocatedEntry,
        locate_source,
    )

    with lease.checked_index() as issued:
        if issued is not source or query.ledger is not source.ledger:
            raise PermissionError("compressed index belongs to another source")
        query.require_active()
        origin_width = len(str(ORIGIN_INDEX))
        if query.length <= origin_width and query.band(0, origin_width) < ORIGIN_INDEX:
            index = query.band(0, origin_width)
            result = source.select_cut(
                index - 1,
                charge_work=charge_work,
                charge_bits=charge_bits,
                spatial=True,
            )
            return SignedSourceCut(result.value(), 0, 0)
        located = locate_source(
            source.weighted_clock(charge_work, charge_bits),
            source,
            query,
            charge_work,
            charge_bits,
        )
        source.require_active()
        if isinstance(located, LocatedEntry):
            return GrammarEntryCut(
                lease,
                query,
                located,
                _GrammarEntryAuthority(_GRAMMAR_ENTRY_ISSUER, lease),
            )
        return located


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
        from number_compiler.sequences.comma.compressed_index_source import (
            GrammarIndexQuery,
        )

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
