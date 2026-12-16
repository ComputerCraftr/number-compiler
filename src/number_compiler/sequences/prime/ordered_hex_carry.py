"""Ordered hexadecimal carry readout of a bounded consecutive-prime source."""

from __future__ import annotations

from collections.abc import Callable
from contextlib import ExitStack
from dataclasses import dataclass, field
from functools import lru_cache
from math import lcm

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    multiply_entries,
)
from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG
from number_compiler.sequences.prime.limits import PrimeLimit

MAX_ROWS = 1025
START_PRIME = 7
# A bounded discovery ceiling, checked against the requested source rank.
_MAX_PRIME = 8192
_HISTOGRAM_PREFIX_MIN_ROWS = 128
_HEX = "0123456789abcdef"
_IDENTITY: MatrixEntries = (1, 0, 0, 1)
_ZERO: MatrixEntries = (0, 0, 0, 0)


def _mod(entries: MatrixEntries, modulus: int) -> MatrixEntries:
    a, b, c, d = entries
    return a % modulus, b % modulus, c % modulus, d % modulus


def _product(left: MatrixEntries, right: MatrixEntries) -> MatrixEntries:
    return _mod(multiply_entries(left, right), 25)


def _digit(digit: int) -> MatrixEntries:
    return (digit, 1, 1, 0)


def _prepend(digit: int, suffix: MatrixEntries) -> MatrixEntries:
    a, b, c, d = suffix
    return (digit * a + c) % 25, (digit * b + d) % 25, a, b


def _fold(digits: tuple[int, ...]) -> MatrixEntries:
    a, b, c, d = _IDENTITY
    for digit in digits:
        a, b, c, d = (a * digit + b) % 25, a, (c * digit + d) % 25, c
    return a, b, c, d


def _digits(value: int) -> tuple[int, ...]:
    """Unpack a positive integer into physical most-significant-first nibbles."""
    digits: list[int] = []
    while value:
        value, digit = divmod(value, 16)
        digits.append(digit)
    return tuple(reversed(digits))


@lru_cache(maxsize=1)
def _nibble_tables() -> tuple[bytes, bytes]:
    """Create fixed byte-to-nibble translations only for a literal read."""
    return bytes(value & 15 for value in range(256)), bytes(
        value >> 4 for value in range(256)
    )


def _numeric_hex_digits(value: int) -> tuple[int, ...]:
    """Decode a positive physical word in MSF order without text conversion."""
    if value <= 0:
        raise ValueError("hexadecimal output must be positive")
    encoded = value.to_bytes((value.bit_length() + 7) // 8, "little")
    lower, upper = _nibble_tables()
    digits = bytearray(2 * len(encoded))
    digits[::2] = encoded.translate(lower)
    digits[1::2] = encoded.translate(upper)
    if digits[-1] == 0:
        digits.pop()
    digits.reverse()
    return tuple(digits)


def render_hex_runs(runs: tuple[tuple[int, int], ...]) -> str:
    return "".join(_HEX[digit] * count for digit, count in reversed(runs))


@dataclass(frozen=True, slots=True)
class _Lift:
    """Pair whose second matrix is (I + 5E)A modulo 25."""

    base: MatrixEntries
    defect: MatrixEntries
    odd: bool

    def append(self, right: _Lift) -> _Lift:
        a, b, c, d = self.base
        # Each digit has determinant -1, so the inverse exists modulo five.
        inverse = (-d, b, c, -a) if self.odd else (d, -b, -c, a)
        u, v, w, z = multiply_entries(
            multiply_entries(_mod(self.base, 5), right.defect), _mod(inverse, 5)
        )
        e, f, g, h = self.defect
        return _Lift(
            _product(self.base, right.base),
            ((e + u) % 5, (f + v) % 5, (g + w) % 5, (h + z) % 5),
            self.odd != right.odd,
        )

    def second(self) -> MatrixEntries:
        a, b, c, d = self.defect
        return _product((1 + 5 * a, 5 * b, 5 * c, 1 + 5 * d), self.base)


@lru_cache(maxsize=16)
def _digit_powers(digit: int) -> tuple[MatrixEntries, ...]:
    """Fixed coefficient-ring table, indexed only by a hexadecimal digit."""
    powers = [_IDENTITY]
    product = _prepend(digit, _IDENTITY)
    # In this alphabet the digit matrices have order at most 100 mod 25.
    while product != _IDENTITY:
        if len(powers) == 100:
            raise ArithmeticError("hexadecimal digit cycle exceeds its fixed bound")
        powers.append(product)
        product = _prepend(digit, product)
    return tuple(powers)


def _repeat_digit(digit: int, count: int) -> MatrixEntries:
    powers = _digit_powers(digit)
    return powers[count % len(powers)]


def repeat_hex_digit(digit: int, count: int) -> MatrixEntries:
    """Power one emitted hexadecimal coefficient in the mod-25 ring."""
    if (
        type(digit) is not int
        or not 0 <= digit < 16
        or type(count) is not int
        or count < 0
    ):
        raise ValueError("invalid hexadecimal matrix run")
    return _repeat_digit(digit, count)


@lru_cache(maxsize=256)
def _lift_powers(a: int, b: int) -> tuple[int, tuple[_Lift, ...]]:
    """Return fixed-ring powers for one ordered pair of congruent digits."""
    period = lcm(len(_digit_powers(a)), len(_digit_powers(b)))
    value = _Lift(_digit(a), (0, (b - a) // 5 % 5, 0, 0), True)
    powers: list[_Lift] = []
    for _ in range((period - 1).bit_length()):
        powers.append(value)
        value = value.append(value)
    return period, tuple(powers)


def _repeat_pair(a: int, b: int, count: int) -> tuple[MatrixEntries, MatrixEntries]:
    if a == b:
        product = _repeat_digit(a, count)
        return product, product
    if (b - a) % 5:
        return _repeat_digit(a, count), _repeat_digit(b, count)
    period, powers = _lift_powers(a, b)
    remaining = count % period
    lift = _Lift(_IDENTITY, _ZERO, False)
    while remaining:
        bit = remaining & -remaining
        lift = lift.append(powers[bit.bit_length() - 1])
        remaining -= bit
    return lift.base, lift.second()


@dataclass(frozen=True, slots=True)
class HexCarryRow:
    prime: int
    _left_runs: tuple[tuple[int, int], ...] = field(repr=False)
    _right_runs: tuple[tuple[int, int], ...] = field(repr=False)
    matrices_mod25: tuple[MatrixEntries, MatrixEntries]
    input_digits: int
    carry_updates: int
    rejected_lift_digits: int
    stable_runs: int
    matrix_fragments: int
    _right_histogram: tuple[int, ...] = field(repr=False, compare=False)

    @property
    def unswapped(self) -> str:
        return render_hex_runs(self._left_runs)

    @property
    def swapped(self) -> str:
        return render_hex_runs(self._right_runs)

    @property
    def retained_nodes(self) -> int:
        """Return the output storage charge for both ordered runs."""
        return (
            16
            + sum(count for _, count in self._left_runs)
            + 2 * sum(count for _, count in self._right_runs)
        )

    @property
    def successor_histogram(self) -> tuple[int, ...]:
        """Return the physical histogram issued for the next source row."""
        return self._right_histogram

    def packet(self) -> dict[str, object]:
        return {
            "multiplier": self.prime,
            "unswapped": self.unswapped,
            "swapped": self.swapped,
            "matrices_mod5": tuple(_mod(matrix, 5) for matrix in self.matrices_mod25),
            "matrices_mod25": self.matrices_mod25,
            "input_digits": self.input_digits,
            "paired_carry_updates": self.carry_updates,
            "rejected_lift_digits": self.rejected_lift_digits,
            "powered_stable_runs": self.stable_runs,
            "matrix_fragments": self.matrix_fragments,
        }


def _swap(digit: int) -> int:
    return 12 - digit if digit in (1, 11) else digit


def _literal_row(prime: int, counts: tuple[int, ...]) -> HexCarryRow:
    source = swapped = 0
    for digit in range(1, 16):
        count = counts[digit]
        if count:
            shift = 4 * count
            repunit = ((1 << shift) - 1) // 15
            source = (source << shift) + digit * repunit
            swapped = (swapped << shift) + _swap(digit) * repunit
    if not source:
        raise ValueError("hexadecimal carry source has no nonzero digits")
    left = _numeric_hex_digits(prime * source)
    right = _numeric_hex_digits(prime * swapped)
    right_counts = [0] * 16
    for digit in right:
        right_counts[digit] += 1
    return HexCarryRow(
        prime,
        tuple((digit, 1) for digit in reversed(left)),
        tuple((digit, 1) for digit in reversed(right)),
        (_fold(left), _fold(right)),
        sum(counts[1:]),
        0,
        0,
        0,
        len(left) + len(right),
        tuple(right_counts),
    )


def carry_run_pair(
    prime: int,
    left: int,
    right: int,
    count: int,
    carry_left: int,
    carry_right: int,
) -> tuple[int, int, list[tuple[int, int, int]]]:
    """Apply one admitted repeated run in multiplication order."""
    if (
        any(
            type(item) is not int
            for item in (prime, left, right, count, carry_left, carry_right)
        )
        or prime < 1
        or not (0 <= left < 16 and 0 <= right < 16)
        or not (0 <= carry_left < prime and 0 <= carry_right < prime)
        or count < 0
    ):
        raise ValueError("invalid hexadecimal run or receiving carry")
    return _carry_run_pair(prime, left, right, count, carry_left, carry_right)


def _carry_run_pair(
    prime: int,
    left: int,
    right: int,
    count: int,
    carry_left: int,
    carry_right: int,
) -> tuple[int, int, list[tuple[int, int, int]]]:
    """Fold a run issued by the authenticated row source."""
    weighted_left, weighted_right = prime * left, prime * right
    parts: list[tuple[int, int, int]] = []
    while count:
        next_left, a = divmod(weighted_left + carry_left, 16)
        next_right, b = divmod(weighted_right + carry_right, 16)
        if next_left == carry_left and next_right == carry_right:
            parts.append((a, b, count))
            break
        parts.append((a, b, 1))
        carry_left, carry_right = next_left, next_right
        count -= 1
    return carry_left, carry_right, parts


def _paired_row(prime: int, counts: tuple[int, ...]) -> HexCarryRow:
    left_chunks: list[tuple[int, int]] = []
    right_chunks: list[tuple[int, int]] = []
    right_counts = [0] * 16
    carry_left = carry_right = width = updates = rejected = powers = 0
    left = right = _IDENTITY
    for digit in range(15, 0, -1):
        count = counts[digit]
        if not count:
            continue
        width += count
        # The source issues positive primes and hexadecimal digits. Each
        # physical step preserves the carry interval [0, prime).
        carry_left, carry_right, parts = _carry_run_pair(
            prime, digit, _swap(digit), count, carry_left, carry_right
        )
        updates += len(parts)
        for a, b, repeats in parts:
            left_chunks.append((a, repeats))
            right_chunks.append((b, repeats))
            right_counts[b] += repeats
            # Carry visits the units first. Each new fragment is more significant.
            if repeats == 1:
                left, right = _prepend(a, left), _prepend(b, right)
            else:
                first, second = _repeat_pair(a, b, repeats)
                left, right = _product(first, left), _product(second, right)
                powers += 1
            rejected += repeats if (a - b) % 5 else 0
    upper_left = _digits(carry_left)
    upper_right = _digits(carry_right)
    left_chunks.extend((digit, 1) for digit in reversed(upper_left))
    right_chunks.extend((digit, 1) for digit in reversed(upper_right))
    for digit in upper_right:
        right_counts[digit] += 1
    return HexCarryRow(
        prime,
        tuple(left_chunks),
        tuple(right_chunks),
        (_product(_fold(upper_left), left), _product(_fold(upper_right), right)),
        width,
        updates,
        rejected,
        powers,
        2 * updates + len(upper_left) + len(upper_right),
        tuple(right_counts),
    )


def _advance_histogram(prime: int, histogram: tuple[int, ...]) -> tuple[int, ...]:
    """Apply the swapped lane without constructing its word or matrices."""
    counts = [0] * 16
    carry = 0
    for digit in range(15, 0, -1):
        remaining = histogram[digit]
        weighted = prime * _swap(digit)
        while remaining:
            following, emitted = divmod(weighted + carry, 16)
            if following == carry:
                counts[emitted] += remaining
                break
            counts[emitted] += 1
            remaining -= 1
            carry = following
    while carry:
        carry, emitted = divmod(carry, 16)
        counts[emitted] += 1
    return tuple(counts)


class PrimeHexCarry:
    """Retain one completed arithmetic row on an authenticated prime prefix."""

    def __init__(
        self,
        *,
        max_states: int,
        max_work: int,
        max_stages: int,
        paired: bool | None = None,
        native_histogram: bool = False,
        native_window: bool = False,
    ) -> None:
        self._rank = CoprimeRankDAG((2,), max_states=max_states, max_work=max_work)
        self._max_stages = max_stages
        self._paired = paired
        self._native_requested = paired is None or native_histogram or native_window
        self._native_window_requested = paired is None or native_window
        self._native_checked = False
        self._native_step: Callable[[int, tuple[int, ...]], tuple[int, ...]] | None = (
            None
        )
        self._native_window_step: (
            Callable[
                [tuple[int, ...], tuple[int, ...], int],
                tuple[tuple[int, ...] | None, int, int],
            ]
            | None
        ) = None
        self.native_factor_segments = 0
        self.native_histogram_steps = 0
        self.native_window_batches = self.native_window_steps = 0
        self._source = self._rank.factor_source_identity()
        self._scratch = self._rank.ledger.register("prime-hex-carry", "temporary_work")
        self._retained = self._rank.ledger.register(
            "prime-hex-carry-row", "source image"
        )
        self._retained_nodes = 0
        self._index = -1
        self._histogram: tuple[int, ...] = (0, 0, 1) + (0,) * 13
        self._row: HexCarryRow | None = None
        self._closed = False
        self.rows_computed = 0
        self.histogram_only_steps = 0
        self.input_digits = self.carry_updates = self.rejected_lift_digits = 0
        self.matrix_fragments = 0

    def read(self, index: int) -> HexCarryRow:
        if self._closed or not self._rank.is_current_factor_source(self._source):
            raise ValueError("hexadecimal carry source is closed or changed")
        if type(index) is not int or not 0 <= index < MAX_ROWS or index < self._index:
            raise ValueError("hexadecimal carry requires a bounded forward prime index")
        # Automatic batching amortizes admission over the unread prefix. A
        # short continuation after a long jump still uses the literal row.
        if (
            self._paired is None
            and index - self._index - 1 >= _HISTOGRAM_PREFIX_MIN_ROWS
        ):
            from number_compiler.sequences.prime.balanced_count import default_on_host

            if default_on_host():
                self._load_native()
                if self._native_window_step is not None:
                    return self._read_projected_prefix(index)
        if self._paired and index - self._index >= _HISTOGRAM_PREFIX_MIN_ROWS:
            return self._read_projected_prefix(index)
        evaluate = _paired_row if self._paired else _literal_row
        while self._index < index:
            prime = self._factor_at(self._index + 4)
            width = sum(self._histogram)
            self._consume_row(
                self._index + 1,
                prime,
                width,
                None,
                evaluate,
            )
        if self._row is None:
            raise RuntimeError("hexadecimal carry has no completed source row")
        return self._row

    def _factor_at(self, factor_index: int) -> int:
        while self._rank.factor_count <= factor_index:
            prime, _, _ = self._rank.advance_verified_phase_lane(
                _MAX_PRIME, max_stages=self._max_stages
            )
            if prime is None:
                raise ValueError("hexadecimal carry prime discovery exceeded its bound")
            self._source = self._rank.factor_source_identity()
        return self._rank.factor_at(factor_index, self._source)

    def _read_projected_prefix(self, index: int) -> HexCarryRow:
        skipped = index - self._index - 1
        batches = window_steps = 0
        with self._rank.ledger.reservation(self._scratch, nodes=64):
            histogram = self._histogram
            cursor = self._index + 1
            if self._native_window_requested:
                self._load_native()
            while cursor < index:
                width = sum(histogram)
                attempt = self._try_window(cursor, index, histogram, width)
                if attempt is not None:
                    histogram, size = attempt
                    batches += 1
                    window_steps += size
                    cursor += size
                    continue
                prime = self._factor_at(cursor + 3)
                self._rank.charge_many(width + 1, width * prime.bit_length())
                histogram = self._advance_histogram(prime, histogram, width)
                cursor += 1
        prime = self._factor_at(index + 3)
        row = self._consume_row(index, prime, sum(histogram), histogram, _paired_row)
        self.histogram_only_steps += skipped
        self.native_window_batches += batches
        self.native_window_steps += window_steps
        return row

    def _try_window(
        self, cursor: int, index: int, histogram: tuple[int, ...], width: int
    ) -> tuple[tuple[int, ...], int] | None:
        native = self._native_window_step
        if native is None or width > 1 << 40:
            return None
        ledger = self._rank.ledger
        if (
            self._rank.max_states is not None
            and ledger.nodes + 64 > self._rank.max_states
        ):
            return None
        try:
            ledger.reserve(self._scratch, nodes=64)
        except BlockContextBudgetExceeded:
            return None
        try:
            end = min(index, cursor + 64)
            if cursor == 0 and self._rank.factor_count < 3:
                self._factor_at(2)
            factors = None
            if self._rank.factor_count == cursor + 3:
                factors = self._rank.advance_verified_segment(
                    _MAX_PRIME,
                    end - cursor,
                    max_stages=self._max_stages,
                    scratch=self._scratch,
                )
                if factors is not None:
                    self._source = self._rank.factor_source_identity()
                    self.native_factor_segments += 1
            if factors is None:
                factors = tuple(self._factor_at(i + 3) for i in range(cursor, end))
            if not self._rank.is_current_factor_source(self._source):
                raise ValueError("hexadecimal carry source changed")
            maximum = self._rank.max_work
            allowance = (
                (1 << 64) - 1
                if maximum is None
                else min((1 << 64) - 1, maximum - self._rank.work)
            )
            try:
                projected, work, bit_work = native(factors, histogram, allowance)
            except NotImplementedError:
                return None
            if (
                type(work) is not int
                or not 0 <= work <= allowance
                or type(bit_work) is not int
                or bit_work < 0
            ):
                raise ValueError("invalid native hexadecimal window response")
            self._rank.charge_many(work, bit_work)
            if projected is None:
                raise PrimeLimit("work")
            if (
                type(projected) is not tuple
                or len(projected) != 16
                or any(type(x) is not int or x < 0 for x in projected)
                or work < len(factors)
            ):
                raise ValueError("invalid native hexadecimal window response")
            return projected, len(factors)
        finally:
            ledger.release(self._scratch, nodes=64)

    def _load_native(self) -> None:
        if self._native_requested and not self._native_checked:
            from number_compiler.sequences.prime.balanced_count import load_kernel

            kernel = load_kernel()
            self._native_step = getattr(kernel, "hex_histogram", None)
            self._native_window_step = (
                getattr(kernel, "hex_window", None)
                if self._native_window_requested
                else None
            )
            self._native_checked = True

    def _advance_histogram(
        self, prime: int, histogram: tuple[int, ...], width: int
    ) -> tuple[int, ...]:
        self._load_native()
        if self._native_step is not None and prime <= 0x7FFFFFFF and width <= 1 << 55:
            result = self._native_step(prime, histogram)
            self.native_histogram_steps += 1
            return result
        return _advance_histogram(prime, histogram)

    def _consume_row(
        self,
        index: int,
        prime: int,
        width: int,
        histogram: tuple[int, ...] | None,
        evaluate: Callable[[int, tuple[int, ...]], HexCarryRow],
    ) -> HexCarryRow:
        self._rank.charge_many(width + 1, width * prime.bit_length())
        with self._rank.ledger.reservation(self._scratch, nodes=256 + 8 * width):
            counts = self._histogram if histogram is None else histogram
            row = evaluate(prime, counts)
            retained = row.retained_nodes
            if retained > self._retained_nodes:
                self._rank.ledger.reserve(
                    self._retained, nodes=retained - self._retained_nodes
                )
                self._retained_nodes = retained
        self._index = index
        self._row, self._histogram = row, row.successor_histogram
        self.rows_computed += 1
        self.input_digits += row.input_digits
        self.carry_updates += row.carry_updates
        self.rejected_lift_digits += row.rejected_lift_digits
        self.matrix_fragments += row.matrix_fragments
        return row

    def close(self) -> None:
        if self._closed:
            return
        with ExitStack() as cleanup:
            cleanup.callback(self._rank.close)
            cleanup.callback(self._rank.ledger.mark_disposed, self._scratch)
            cleanup.callback(self._rank.ledger.mark_disposed, self._retained)
            self._rank.ledger.release(self._retained, nodes=self._retained_nodes)
        self._row = None
        self._histogram = (0, 0, 1) + (0,) * 13
        self._closed = True
