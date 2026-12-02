"""Demanded decimal words from an authenticated factored Entry locator."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.entry_decimal import (
    Charge,
    _floor_decimal,
    compact_locator_carry,
    grammar_locator_carry,
)
from number_compiler.sequences.comma.literal_query_cut import (
    MAX_RATIONAL_BAND_DIGITS,
    LiteralQueryCut,
    literal_query_cut,
)

if TYPE_CHECKING:
    from collections.abc import Callable

    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
    from number_compiler.sequences.comma.source_sector_candidate import EntrySector


def _at_most_scaled(
    value: int, coefficient: int, places: int, charge_bits: Charge
) -> bool:
    high = _floor_decimal(value, places, charge_bits)
    if high != coefficient:
        return high < coefficient
    charge_bits(abs(value).bit_length() + 4 * places + 1)
    scale: int = 10**places
    return value % scale == 0


@dataclass(frozen=True, slots=True)
class RationalEntryCut:
    """A checked physical cut bound to an existing integer query and its clock."""

    index: int
    coefficient: int
    exponent: int
    multiplier: int
    beta: int
    numerator: int
    offset: int
    denominator: int

    @property
    def operand_bits(self) -> int:
        return (
            self.index.bit_length()
            + self.denominator.bit_length()
            + abs(self.offset).bit_length()
            + abs(self.numerator).bit_length()
            + 64
        )

    def value(self) -> int:
        """Construct the endpoint only for an explicit scalar fallback."""
        scale: int = 10**self.exponent
        origin = (self.numerator * scale + self.offset) // self.denominator
        return (
            self.coefficient * scale
            + self.multiplier * (self.index - origin)
            + self.beta
        )

    def word(
        self,
        start: int,
        count: int,
        *,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> tuple[int, ...]:
        value, width = self.packed_value(
            start,
            count,
            charge_work=charge_work,
            charge_bits=charge_bits,
            report=report,
        )
        return digits_lsd(value, 10, width)

    def packed_value(
        self,
        start: int,
        count: int,
        *,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> tuple[int, int]:
        """Issue one bounded decimal band after resolving only its inlet seam."""
        if not 0 <= start or not 1 <= count <= MAX_RATIONAL_BAND_DIGITS:
            raise ValueError("invalid factored Entry band request")
        charge_work(1)
        if start > self.exponent:
            return 0, count
        low_count = min(count, self.exponent - start)
        value = (
            self._low_word(start, low_count, charge_work, charge_bits, report)
            if low_count
            else 0
        )
        if low_count < count:
            value += self.coefficient * 10**low_count
        return value, count

    def _low_word(
        self,
        start: int,
        count: int,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> int:
        source, entry_high, entry_low = self._operands(
            start, count, charge_work, charge_bits
        )
        seam = self._seam(
            source, entry_low, self.beta, charge_work, charge_bits, report
        )
        if count <= 16:
            key = (
                keys.COMMA_DECIMAL_RATIONAL_COMPACT_WORDS
                if start <= 32
                else keys.COMMA_DECIMAL_RATIONAL_GATED_WORDS
            )
            report(key, 1)
        radix: int = 10**count
        return (self.multiplier * (source.high - entry_high) + seam) % radix

    def _operands(
        self,
        start: int,
        count: int,
        charge_work: Charge,
        charge_bits: Charge,
    ) -> tuple[LiteralQueryCut, int, tuple[int, int]]:
        denominator = self.denominator
        source = literal_query_cut(
            self.index,
            start,
            count,
            denominator,
            self.multiplier,
            max_operand_bits=self.operand_bits,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        if source is None:
            raise BlockContextBudgetExceeded(
                "comma rational input cut exceeds its operand bound"
            )
        base: int = 10**count
        modulus = denominator * base
        power = self.exponent - start
        offset_quotient = _floor_decimal(self.offset, start, charge_bits)
        charge_work(1 + power.bit_length())
        charge_bits(
            2 * modulus.bit_length() * max(1, power.bit_length())
            + abs(self.numerator).bit_length()
            + abs(offset_quotient).bit_length()
        )
        phase = (self.numerator * pow(10, power, modulus) + offset_quotient) % modulus
        entry_high, entry_phase = divmod(phase, denominator)
        return source, entry_high, (entry_phase - offset_quotient, self.offset)

    def _seam(
        self,
        source: LiteralQueryCut,
        entry_low: tuple[int, int],
        beta: int,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> int:
        if source.places <= 32:
            return compact_locator_carry(
                source.compact_low(),
                entry_low,
                source.places,
                source.multiplier,
                beta,
                self.denominator,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )

        def threshold(value: int, complement: bool) -> bool:
            result = source.remainder_ge(value, complement)
            report(keys.COMMA_DECIMAL_RATIONAL_THRESHOLD_READS, 1)
            return result

        return grammar_locator_carry(
            source.quotient(),
            entry_low,
            source.places,
            source.multiplier,
            beta,
            self.denominator,
            threshold,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )

    def normalized_operand(
        self,
        start: int,
        count: int,
        *,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> tuple[int, int] | None:
        """Issue the offset band and its signed multiplier inlet, never the endpoint."""
        if start + count > self.exponent:
            return None
        source, entry_high, entry_low = self._operands(
            start, count, charge_work, charge_bits
        )
        offset_band, borrow = self._normalized_band(
            source, entry_high, entry_low, count, charge_work, charge_bits, report
        )
        inlet = self._seam(
            source, entry_low, self.beta, charge_work, charge_bits, report
        )
        return offset_band, inlet - self.multiplier * borrow

    def _normalized_band(
        self,
        source: LiteralQueryCut,
        entry_high: int,
        entry_low: tuple[int, int],
        count: int,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> tuple[int, int]:
        borrow = self._seam(
            source.with_multiplier(1), entry_low, 0, charge_work, charge_bits, report
        )
        if borrow not in (-1, 0):
            raise AssertionError("normalized Entry offset has an invalid borrow")
        return (source.high - entry_high + borrow) % 10**count, borrow

    def normalized_band(
        self,
        start: int,
        count: int,
        *,
        charge_work: Charge,
        charge_bits: Charge,
        report: Callable[[str, int], None],
    ) -> int | None:
        """Read normalized source digits when the inlet is already authenticated."""
        if start + count > self.exponent:
            return None
        source, entry_high, entry_low = self._operands(
            start, count, charge_work, charge_bits
        )
        band, _borrow = self._normalized_band(
            source, entry_high, entry_low, count, charge_work, charge_bits, report
        )
        return band


def read_wide_rational_band(
    owner: RankFreeCommaTerm, view: RationalEntryCut, start: int, count: int
) -> tuple[int, ...] | None:
    """Read a demanded scalar band before opening any individual words."""
    if not 16 < count <= MAX_RATIONAL_BAND_DIGITS:
        return None
    if owner._decimal_view is not view:
        raise PermissionError("rational band has a foreign Entry source")
    reservation = owner._decimal_reservation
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
            charge_work=owner._charge,
            charge_bits=owner._charge_bits,
            report=owner.ledger.bump,
        )
        owner._validate_decimal_cut()
        owner.ledger.bump(keys.COMMA_DECIMAL_RATIONAL_BAND_READS)
        return digits
    finally:
        reservation.release(nodes=nodes)


def admit_rational_entry(
    index: int,
    exponent: int,
    sector: EntrySector,
    numerator: int,
    offset: int,
    denominator: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> RationalEntryCut | None:
    """Select a finite Entry prefix without resolving its origin or offset t."""
    length = sector.cycle_length
    multiplier, remainder = divmod(sector.period, length)
    if remainder or exponent % 924 != sector.phase or sector.delta != 0:
        return None
    charge_work(2 + exponent.bit_length())
    charge_bits(
        index.bit_length()
        + denominator.bit_length() * (2 + exponent.bit_length())
        + abs(numerator).bit_length()
        + abs(offset).bit_length()
        + 32
    )
    scaled_index = denominator * index
    if _floor_decimal(scaled_index - offset, exponent, charge_bits) < numerator:
        return None
    # Reduce the factored origin modulo the carry clock. Its integrality
    # follows from the authenticated duration fold, before this call.
    clock_modulus = denominator * length
    origin_phase = (
        (numerator * pow(10, exponent, clock_modulus) + offset) % clock_modulus
    ) // denominator
    phase = (index % length - origin_phase) % length
    boundary_cost = multiplier * (-phase % length) + sector.offset + sector.headroom
    # Rearrange Mt + M*(-t mod L) + u + H <= 10**exponent
    # before multiplying by the fixed denominator. No integer t is formed.
    if not _at_most_scaled(
        multiplier * (scaled_index - offset) + denominator * boundary_cost,
        multiplier * numerator + denominator,
        exponent,
        charge_bits,
    ):
        return None
    beta = sector.offset + sector.entry_displacement[phase] - multiplier * phase
    return RationalEntryCut(
        index,
        sector.leading,
        exponent,
        multiplier,
        beta,
        numerator,
        offset,
        denominator,
    )
