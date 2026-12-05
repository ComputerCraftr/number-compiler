"""Bounded arithmetic for decimal cuts of an already admitted Entry action.

A sector record alone does not prove a Comma path. The caller supplies the
record from the active source-cycle lease and enforces that lease's lifetime.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.sequences.comma.source_sector_candidate import EntrySector

Charge = Callable[[int], None]


def floor_decimal_scale(value: int, places: int, charge_bits: Charge) -> int:
    """Compute floor(value / 10**places) without allocating a distant scale."""
    if places and 3 * places >= abs(value).bit_length():
        return -int(value < 0)
    charge_bits(max(1, abs(value).bit_length()) + 4 * places + 1)
    scale: int = 10**places
    return value // scale


def _within_decimal_scale(value: int, places: int, charge_bits: Charge) -> bool:
    if value < 0:
        return False
    if places and value.bit_length() <= 3 * places:
        return True
    if value.bit_length() > 4 * places + 1:
        return False
    charge_bits(value.bit_length() + 4 * places + 1)
    scale: int = 10**places
    return value <= scale


def finish_entry_word(
    low_digits: tuple[int, ...], coefficient: int, count: int
) -> tuple[int, ...]:
    """Append the physical leading digit and then zero-extend the cut."""
    missing = count - len(low_digits)
    if missing:
        return low_digits + (coefficient,) + (0,) * (missing - 1)
    return low_digits


@dataclass(frozen=True, slots=True)
class EntryOffsetCut:
    """A source-issued fixed-sector affine decimal cut.

    The cut is a query coordinate, never a semantic action or tile key.
    """

    coefficient: int
    exponent: int
    multiplier: int
    cut: int
    beta: int

    def value(self) -> int:
        """Materialize the admitted scalar only when explicitly requested."""
        scale: int = 10**self.exponent
        return self.coefficient * scale + self.multiplier * self.cut + self.beta

    def packed_value(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, int]:
        """Issue one bounded numeric decimal word from the certified affine cut."""
        if (
            type(start) is not int
            or start < 0
            or type(count) is not int
            or not 1 <= count <= 16
            or not callable(charge_work)
            or not callable(charge_bits)
        ):
            raise ValueError("invalid Entry decimal word request")
        charge_work(1)
        if start > self.exponent:
            return 0, count
        if start == self.exponent:
            return self.coefficient, count
        low_count = min(count, self.exponent - start)
        upper_bits = (
            max(
                self.cut.bit_length() + self.multiplier.bit_length(),
                abs(self.beta).bit_length(),
            )
            + 1
        )
        if start and 3 * start >= upper_bits:
            value = 0
        else:
            end = start + low_count
            if 3 * end >= self.cut.bit_length():
                tail = self.cut
            else:
                charge_bits(4 * end + self.cut.bit_length())
                tail = self.cut % 10**end
            charge_bits(
                tail.bit_length()
                + self.multiplier.bit_length()
                + abs(self.beta).bit_length()
            )
            portion = floor_decimal_scale(
                self.multiplier * tail + self.beta, start, charge_bits
            )
            value = portion % 10**low_count
        if low_count < count:
            value += self.coefficient * 10**low_count
        return value, count

    def word(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, ...]:
        """Read physical digits in units-first order without building the endpoint."""
        value, count = self.packed_value(
            start, count, charge_work=charge_work, charge_bits=charge_bits
        )
        return digits_lsd(value, 10, count)

    def packed16(self, start: int, *, charge_work: Charge, charge_bits: Charge) -> int:
        """Read a 16-digit units-first word, four bits per digit."""
        digits = self.word(start, 16, charge_work=charge_work, charge_bits=charge_bits)
        return sum(digit << (4 * index) for index, digit in enumerate(digits))


def entry_offset_cut(
    sector: EntrySector,
    exponent: int,
    cut: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> EntryOffsetCut | None:
    """Return an affine readout receipt for a guarded Entry cut.

    Only the complete-period Entry prefix is covered. An absent result leaves
    finite germ and Near processing with the source-cycle's existing evaluator.
    """
    if type(sector) is not EntrySector:
        raise TypeError("decimal Entry cut requires an Entry sector")
    if type(exponent) is not int or exponent < 5 or exponent % 924 != sector.phase:
        raise ValueError("Entry sector phase does not match the exponent")
    if type(cut) is not int or cut < 0:
        raise ValueError("Entry cut must be a natural number")
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("Entry cut requires resource chargers")
    charge_work(1)
    multiplier, remainder = divmod(sector.period, sector.cycle_length)
    if remainder:
        return None
    phase = cut % sector.cycle_length
    charge_bits(
        cut.bit_length() + multiplier.bit_length() + sector.headroom.bit_length() + 16
    )
    limit = (
        multiplier * cut
        + multiplier * ((-cut) % sector.cycle_length)
        + sector.offset
        + sector.headroom
    )
    places = exponent + sector.delta
    if not _within_decimal_scale(limit, places, charge_bits):
        return None
    beta = sector.offset + sector.entry_displacement[phase] - multiplier * phase
    return EntryOffsetCut(sector.leading, places, multiplier, cut, beta)


def rational_low_parts(
    coefficient: int,
    offset: int,
    denominator: int,
    exponent: int,
    places: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> tuple[int, int]:
    """Represent the low places of an integral sparse rational as (h*R+ell)/d.

    Here R is 10**places. Only the fixed-denominator modular phase is powered.
    This arithmetic requires a source-authenticated rational from the caller.
    """
    if (
        type(coefficient) is not int
        or type(offset) is not int
        or type(denominator) is not int
        or denominator <= 0
        or type(exponent) is not int
        or exponent < 0
        or type(places) is not int
        or not 0 <= places <= exponent
        or not callable(charge_work)
        or not callable(charge_bits)
    ):
        raise ValueError("invalid sparse rational decimal cut")
    charge_work(1 + exponent.bit_length())
    charge_bits(
        2 * denominator.bit_length() * max(1, exponent.bit_length())
        + coefficient.bit_length()
        + abs(offset).bit_length()
    )
    if (coefficient * pow(10, exponent, denominator) + offset) % denominator:
        raise ValueError("sparse rational locator is not integral")
    quotient = floor_decimal_scale(offset, places, charge_bits)
    phase = (
        coefficient * pow(10, exponent - places, denominator) + quotient
    ) % denominator
    return phase - quotient, offset


def compact_locator_carry(
    index_low: tuple[int, int],
    entry_low: tuple[int, int],
    places: int,
    multiplier: int,
    beta: int,
    denominator: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> int:
    """Project a signed affine locator across one decimal cut.

    Each input pair denotes (h*10**places+ell)/denominator. Values must be
    authenticated and integral low residues issued for the same cut.
    """
    if (
        type(index_low) is not tuple
        or len(index_low) != 2
        or type(entry_low) is not tuple
        or len(entry_low) != 2
        or any(type(value) is not int for value in (*index_low, *entry_low))
        or type(places) is not int
        or places < 0
        or type(multiplier) is not int
        or multiplier < 0
        or type(beta) is not int
        or type(denominator) is not int
        or denominator <= 0
        or not callable(charge_work)
        or not callable(charge_bits)
    ):
        raise ValueError("invalid compact locator carry")
    charge_work(1)
    high = multiplier * (index_low[0] - entry_low[0])
    low = multiplier * (index_low[1] - entry_low[1]) + denominator * beta
    charge_bits(high.bit_length() + abs(low).bit_length() + denominator.bit_length())
    return (high + floor_decimal_scale(low, places, charge_bits)) // denominator


def grammar_locator_carry(
    quotient: int,
    entry_low: tuple[int, int],
    places: int,
    multiplier: int,
    beta: int,
    denominator: int,
    remainder_ge: Callable[[int, bool], bool],
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> int:
    """Join one authenticated grammar product and its gated remainder test.

    The caller issues quotient U for d*M*(n mod R) = U*R+v. The callback
    checks v >= threshold, or R-v <= threshold when its second argument is
    true. It is invoked only at the boundary where the carry can change.
    """
    if (
        type(quotient) is not int
        or quotient < 0
        or type(entry_low) is not tuple
        or len(entry_low) != 2
        or any(type(value) is not int for value in entry_low)
        or type(places) is not int
        or places < 0
        or type(multiplier) is not int
        or multiplier < 0
        or type(beta) is not int
        or type(denominator) is not int
        or denominator <= 0
        or not callable(remainder_ge)
        or not callable(charge_work)
        or not callable(charge_bits)
    ):
        raise ValueError("invalid grammar locator carry")
    charge_work(1)
    h, ell = entry_low
    low = denominator * beta - multiplier * ell
    charge_bits(quotient.bit_length() + abs(low).bit_length() + abs(h).bit_length())
    q = floor_decimal_scale(low, places, charge_bits)
    a = quotient + q - multiplier * h
    result, residue = divmod(a, denominator)
    if residue != denominator - 1:
        return result
    # Keep a tiny signed offset in the caller's comparison whenever possible.
    if places and 3 * places >= abs(low).bit_length():
        if low == 0:
            return result
        threshold, complement = (-low, False) if low < 0 else (low, True)
    else:
        scale = 10**places
        remainder = low - q * scale
        if remainder == 0:
            return result
        threshold, complement = scale - remainder, False
    comparison = remainder_ge(threshold, complement)
    if type(comparison) is not bool:
        raise ValueError("grammar remainder authority returned a non-boolean")
    return result + int(comparison)
