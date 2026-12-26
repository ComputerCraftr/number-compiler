"""Exact phase arithmetic and bounded carry/borrow frontiers over dyadic cuts.

The phase is only a compact representation of an odd multiplier power modulo
``2**precision``.  It does not authenticate a source, a recurrence, or a
periodic word; family issuers must establish those facts separately.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from typing import Literal

from number_compiler.arithmetic.contracts.input_validation import require_integer

UnitBase = Literal[3, 5, 15]
MAX_DYADIC_PHASE_PRECISION = 16_384


def _unit_order(base: UnitBase, precision: int) -> int:
    """Return the exact multiplicative order for the supported odd units."""
    if precision <= 1:
        return 1
    if base == 3:
        return 2 if precision == 2 else 1 << (precision - 2)
    if base == 5:
        return 1 if precision == 2 else 1 << (precision - 2)
    if precision <= 5:
        return 2
    return 1 << (precision - 4)


class DyadicCoupledStride:
    """Request-local unit powers for one dyadic ring and exponent stride."""

    __slots__ = ("_width", "_stride_log", "_three", "_five", "_fifteen")

    def __init__(self, width: int, stride_log: int) -> None:
        self._width = width
        self._stride_log = stride_log
        self._three: int | None = None
        self._five: int | None = None
        self._fifteen: int | None = None

    @property
    def width(self) -> int:
        return self._width

    @property
    def stride_log(self) -> int:
        return self._stride_log

    def multiplier(self, base: int) -> int:
        if base == 3:
            if self._three is None:
                self._three = self._acquire(base)
            return self._three
        if base == 5:
            if self._five is None:
                self._five = self._acquire(base)
            return self._five
        if base == 15:
            if self._fifteen is None:
                if self._three is not None and self._five is not None:
                    self._fifteen = self._three * self._five % (1 << self.width)
                else:
                    self._fifteen = self._acquire(base)
            return self._fifteen
        raise ValueError("unsupported coupled carry multiplier")

    def _acquire(self, base: int) -> int:
        if self.stride_log >= 1 and self.stride_log + 2 >= self.width:
            return 1
        return pow(base, 1 << self.stride_log, 1 << self.width)


@dataclass(frozen=True, slots=True)
class DyadicUnitPhase:
    """An exponent phase for ``base**n mod 2**precision``.

    ``phase`` is canonical modulo the exact unit order at this precision.
    Moving to lower precision preserves the represented multiplier because
    these supported unit orders are compatible under dyadic reduction.
    """

    base: UnitBase
    precision: int
    phase: int

    def __post_init__(self) -> None:
        if type(self.base) is not int or self.base not in (3, 5, 15):
            raise ValueError("dyadic unit base must be 3, 5, or 15")
        if (
            type(self.precision) is not int
            or not 1 <= self.precision <= MAX_DYADIC_PHASE_PRECISION
        ):
            raise ValueError("dyadic phase precision is outside the supported bound")
        if type(self.phase) is not int or not 0 <= self.phase < _unit_order(
            self.base, self.precision
        ):
            raise ValueError("dyadic phase is not canonical for its unit order")

    @classmethod
    def from_exponent(
        cls, base: UnitBase, exponent: int, precision: int
    ) -> DyadicUnitPhase:
        """Reduce an exact nonnegative exponent to its dyadic unit phase."""
        exponent = require_integer(exponent, "dyadic exponent", 0)
        precision = require_integer(precision, "dyadic precision", 1)
        if precision > MAX_DYADIC_PHASE_PRECISION:
            raise ValueError("dyadic phase precision is outside the supported bound")
        if type(base) is not int or base not in (3, 5, 15):
            raise ValueError("dyadic unit base must be 3, 5, or 15")
        return cls(base, precision, exponent % _unit_order(base, precision))

    @property
    def order(self) -> int:
        return _unit_order(self.base, self.precision)

    @property
    def modulus(self) -> int:
        return 1 << self.precision

    @property
    def multiplier(self) -> int:
        return pow(self.base, self.phase, self.modulus)

    def multiplier_at(self, precision: int) -> int:
        """Return the same action reduced to at most the stored precision."""
        precision = require_integer(precision, "requested precision", 1)
        if precision > self.precision:
            raise ValueError("requested precision exceeds the authenticated phase")
        return pow(self.base, self.phase, 1 << precision)

    def advance(self, steps: int) -> DyadicUnitPhase:
        """Advance the represented temporal exponent by a nonnegative span."""
        steps = require_integer(steps, "phase advance", 0)
        return DyadicUnitPhase(
            self.base, self.precision, (self.phase + steps) % self.order
        )

    def square(self) -> DyadicUnitPhase:
        """Represent the square of this unit multiplier."""
        return DyadicUnitPhase(self.base, self.precision, (2 * self.phase) % self.order)

    def power(self, exponent: int) -> DyadicUnitPhase:
        """Represent a nonnegative power of this unit multiplier."""
        exponent = require_integer(exponent, "phase power", 0)
        return DyadicUnitPhase(
            self.base,
            self.precision,
            (self.phase * exponent) % self.order,
        )


def known_exponent_unit_suffix(
    base: UnitBase, exponent: int, precision: int, *, max_bits: int
) -> int:
    """Project a known forward exponent at a caller-bounded dyadic cut."""
    max_bits = require_integer(max_bits, "dyadic suffix bit budget", 0)
    precision = require_integer(precision, "dyadic precision", 1)
    if precision > max_bits:
        raise ValueError("dyadic suffix exceeds its bit budget")
    return DyadicUnitPhase.from_exponent(base, exponent, precision).multiplier


@dataclass(frozen=True, slots=True)
class DyadicCarryCut:
    """Carry leaving a bounded low-column prefix at one bit cut."""

    position: int
    carry: int


@dataclass(frozen=True, slots=True)
class DyadicCarryFrontier:
    """Requested carries, returned in caller order with the action phase."""

    phase: DyadicUnitPhase
    cuts: tuple[DyadicCarryCut, ...]
    carry_width: int


def dyadic_carry_frontier(
    phase: DyadicUnitPhase,
    source: int,
    offset: int,
    positions: tuple[int, ...],
    *,
    carry_width: int,
    reserve_bits: Callable[[int], None],
) -> DyadicCarryFrontier:
    """Compute low-column affine carries only at the requested dyadic cuts.

    At cut ``j`` the value is
    ``floor((a**n * (source mod 2**j) + (offset mod 2**j)) / 2**j)``
    reduced to ``carry_width`` bits.  The upper input columns are deliberately
    excluded, matching digit-by-digit normalization rather than a quotient of
    the complete affine result.
    """
    source = require_integer(source, "carry source")
    offset = require_integer(offset, "carry offset")
    carry_width = require_integer(carry_width, "carry width", 1)
    if type(phase) is not DyadicUnitPhase:
        raise TypeError("carry frontier requires a typed dyadic phase")
    if type(positions) is not tuple or any(
        type(position) is not int or position < 0 for position in positions
    ):
        raise ValueError("carry positions must be a tuple of nonnegative integers")
    if not callable(reserve_bits):
        raise TypeError("carry frontier requires a scratch reservation callback")
    if not positions:
        return DyadicCarryFrontier(phase, (), carry_width)
    max_position = max(positions)
    required_precision = max_position + carry_width
    if required_precision > phase.precision:
        raise ValueError("carry frontier exceeds the authenticated dyadic phase")

    # Reserve the modular operands before constructing the largest mask or
    # product.  Repeated positions remain repeated in the result by design.
    reserve_bits(
        8
        * (
            required_precision
            + source.bit_length()
            + offset.bit_length()
            + len(positions) * (carry_width + 64)
            + 64
        )
    )
    mask = (1 << carry_width) - 1
    ordered = sorted(set(positions))
    exact = _binary_affine_cuts(
        phase.multiplier_at(required_precision), source, offset, ordered
    )
    # Truncate the observations only. Later cuts still need the high inlet planes.
    by_position = dict(zip(ordered, (carry & mask for carry in exact), strict=True))
    cuts = tuple(
        DyadicCarryCut(position, by_position[position]) for position in positions
    )
    return DyadicCarryFrontier(phase, cuts, carry_width)


def binary_affine_carry_columns(
    gain: int,
    source: int,
    offset: int,
    width: int,
    *,
    reserve_bits: Callable[[int], None],
) -> tuple[int, ...]:
    """Read adjacent outgoing carries from a caller's already-issued gain."""
    gain = require_integer(gain, "affine carry gain", 0)
    source = require_integer(source, "affine carry source")
    offset = require_integer(offset, "affine carry offset")
    width = require_integer(width, "affine carry width", 0, MAX_DYADIC_PHASE_PRECISION)
    if not callable(reserve_bits):
        raise TypeError("affine carry columns require a scratch reservation callback")
    if not width:
        return ()
    carry_width = max(1, gain.bit_length())
    precision = require_integer(
        width + carry_width, "affine carry precision", 1, MAX_DYADIC_PHASE_PRECISION
    )
    reserve_bits(
        8
        * (
            precision
            + source.bit_length()
            + offset.bit_length()
            + width * (carry_width + 64)
            + 64
        )
    )
    return tuple(_binary_affine_cuts(gain, source, offset, range(1, width + 1)))


def _binary_affine_cuts(
    multiplier: int, source: int, offset: int, positions: Sequence[int]
) -> Iterator[int]:
    max_position = positions[-1]
    byte_count = (max_position + 7) // 8
    low_mask = (1 << max_position) - 1
    source_bytes = (source & low_mask).to_bytes(byte_count, "little")
    offset_bytes = (offset & low_mask).to_bytes(byte_count, "little")
    start = 0
    inlet = 0
    for position in positions:
        gap = position - start
        byte, bit = divmod(start, 8)
        if gap == 1:
            source_bit = (source_bytes[byte] >> bit) & 1
            offset_bit = (offset_bytes[byte] >> bit) & 1
            inlet = (inlet + (multiplier if source_bit else 0) + offset_bit) >> 1
        elif gap:
            stop_byte = (position + 7) // 8
            chunk_mask = (1 << gap) - 1
            source_chunk = (
                int.from_bytes(source_bytes[byte:stop_byte], "little") >> bit
            ) & chunk_mask
            offset_chunk = (
                int.from_bytes(offset_bytes[byte:stop_byte], "little") >> bit
            ) & chunk_mask
            inlet = (inlet + multiplier * source_chunk + offset_chunk) >> gap
        yield inlet
        start = position


@dataclass(frozen=True, slots=True)
class DyadicBorrowCut:
    """One exact chunk of a source-bound subtraction at a dyadic cut."""

    position: int
    width: int
    raw_chunk: int
    correction_chunk: int
    physical_chunk: int
    borrow_in: int
    borrow_out: int


@dataclass(frozen=True, slots=True)
class DyadicBorrowFrontier:
    """Chronologically indexed chunk observations for a subtraction."""

    raw_phase: DyadicUnitPhase
    correction_phase: DyadicUnitPhase
    cuts: tuple[DyadicBorrowCut, ...]


def dyadic_difference_word(minuend: int, subtrahend: int, mask: int) -> tuple[int, int]:
    """Return the wrapped difference and incoming borrows of two reduced words."""
    difference = (minuend - subtrahend) & mask
    return difference, minuend ^ subtrahend ^ difference


def dyadic_borrow_frontier(
    raw_phase: DyadicUnitPhase,
    raw_source: int,
    correction_phase: DyadicUnitPhase,
    correction_source: int,
    positions: tuple[int, ...],
    *,
    chunk_width: int,
    reserve_bits: Callable[[int], None],
) -> DyadicBorrowFrontier:
    """Project ``a**n*u - b**m*v`` into bounded ordered dyadic chunks.

    Borrow at a cut is determined by the exact low residues, and each returned
    chunk is the corresponding two's-complement difference modulo its chunk
    width.  This is arithmetic for the two supplied powers; it does not assert
    that either source word is periodic or authorize later recurrence steps.
    """
    raw_source = require_integer(raw_source, "raw borrow source")
    correction_source = require_integer(correction_source, "correction source")
    chunk_width = require_integer(chunk_width, "borrow chunk width", 1)
    if (
        type(raw_phase) is not DyadicUnitPhase
        or type(correction_phase) is not DyadicUnitPhase
    ):
        raise TypeError("borrow frontier requires typed dyadic phases")
    if type(positions) is not tuple or any(
        type(position) is not int or position < 0 for position in positions
    ):
        raise ValueError("borrow positions must be a tuple of nonnegative integers")
    if not callable(reserve_bits):
        raise TypeError("borrow frontier requires a scratch reservation callback")
    if not positions:
        return DyadicBorrowFrontier(raw_phase, correction_phase, ())
    max_precision = max(positions) + chunk_width
    if max_precision > min(raw_phase.precision, correction_phase.precision):
        raise ValueError("borrow frontier exceeds an authenticated dyadic phase")
    reserve_bits(
        8
        * (
            max_precision
            + raw_source.bit_length()
            + correction_source.bit_length()
            + len(positions) * (2 * chunk_width + 96)
            + 96
        )
    )
    raw_multiplier = raw_phase.multiplier_at(max_precision)
    correction_multiplier = correction_phase.multiplier_at(max_precision)
    prefix_mask = (1 << max_precision) - 1
    raw_prefix_window = (raw_multiplier * (raw_source & prefix_mask)) & prefix_mask
    correction_prefix_window = (
        correction_multiplier * (correction_source & prefix_mask)
    ) & prefix_mask
    width_mask = (1 << chunk_width) - 1
    physical_window, borrow_bits = dyadic_difference_word(
        raw_prefix_window, correction_prefix_window, prefix_mask
    )
    terminal_borrow = int(raw_prefix_window < correction_prefix_window)
    chunks_by_position: dict[int, DyadicBorrowCut] = {}
    for position in set(positions):
        borrow_in = (borrow_bits >> position) & 1
        raw_chunk = (raw_prefix_window >> position) & width_mask
        correction_chunk = (correction_prefix_window >> position) & width_mask
        physical_chunk = (physical_window >> position) & width_mask
        high = position + chunk_width
        borrow_out = (
            terminal_borrow if high == max_precision else (borrow_bits >> high) & 1
        )
        chunks_by_position[position] = DyadicBorrowCut(
            position,
            chunk_width,
            raw_chunk,
            correction_chunk,
            physical_chunk,
            borrow_in,
            borrow_out,
        )
    chunks = tuple(chunks_by_position[position] for position in positions)
    return DyadicBorrowFrontier(raw_phase, correction_phase, chunks)


__all__ = [
    "known_exponent_unit_suffix",
    "DyadicBorrowCut",
    "DyadicBorrowFrontier",
    "DyadicCarryCut",
    "DyadicCarryFrontier",
    "DyadicCoupledStride",
    "DyadicUnitPhase",
    "MAX_DYADIC_PHASE_PRECISION",
    "dyadic_borrow_frontier",
    "dyadic_carry_frontier",
]
