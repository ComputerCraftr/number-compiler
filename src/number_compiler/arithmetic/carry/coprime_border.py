"""Finite ordered border responses for coprime reverse multiplication.

The two input borders come from one source. Interior carry is deliberately
retained as a finite set; this does not certify a repeating orbit.
"""

from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd

from number_compiler.arithmetic.carry.constant_run import radix_carry_cell
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import radix_width


@dataclass(frozen=True, slots=True)
class CoprimeBorderRow:
    """One possible output border, coupled to its actual interior carry."""

    incoming: int
    prefix: tuple[int, ...]
    suffix: tuple[int, ...]
    width: int
    low_zero_run: int | None


@dataclass(frozen=True, slots=True)
class CoprimeBorderCertificate:
    """Bounded one-step border set; source and clock are not return authority."""

    source: int
    radix: int
    multiplier: int
    tick: int
    depth: int
    source_width: int
    rows: tuple[CoprimeBorderRow, ...]
    work_used: int

    @property
    def phase(self) -> int:
        """Source clock parity; this is not a periodicity assertion."""
        return self.tick & 1


class _Work:
    """Conservative logical operand-bit budget, reserved before each stage."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        self.used = 0

    def charge(self, amount: int) -> None:
        if amount < 0 or amount > self.limit - self.used:
            raise BlockContextBudgetExceeded("coprime border work cap exhausted")
        self.used += amount


def _width_fits(radix: int, width: int, max_bits: int) -> None:
    """Prove a width cap with integer bounds, refusing ambiguous cases."""
    floor = radix.bit_length() - 1
    ceiling = floor if radix & (radix - 1) == 0 else floor + 1
    if floor * width > max_bits:
        raise BlockContextBudgetExceeded("candidate width exceeds bit cap")
    if ceiling * width > max_bits:
        raise BlockContextBudgetExceeded("candidate width cap is ambiguous")


def _width_charge(bits: int) -> int:
    return 8 * (bits + 1) * (bits.bit_length() + 2)


def _digits(value: int, radix: int, count: int) -> tuple[int, ...]:
    result = [0] * count
    for i in range(count - 1, -1, -1):
        value, result[i] = divmod(value, radix)
    if value:
        raise ArithmeticError("border exceeds its declared width")
    return tuple(result)


def _scan(
    word: tuple[int, ...], radix: int, multiplier: int, carry: int
) -> tuple[tuple[int, ...], int]:
    emitted: list[int] = []
    for digit in word:
        carry, digit_out = radix_carry_cell(radix, multiplier, digit, carry)
        emitted.append(digit_out)
    return tuple(emitted), carry


def _border_rows(
    prefix: tuple[int, ...],
    suffix: tuple[int, ...],
    width: int,
    radix: int,
    multiplier: int,
    max_bits: int,
) -> tuple[CoprimeBorderRow, ...]:
    depth = len(prefix)
    low_digits, _ = _scan(prefix, radix, multiplier, 0)
    zeros = next((i for i, digit in enumerate(low_digits) if digit), None)
    rows: list[CoprimeBorderRow] = []
    for incoming in range(multiplier):
        high_digits, final = _scan(suffix, radix, multiplier, incoming)
        high = ((final,) if final else ()) + tuple(reversed(high_digits))
        first = next((i for i, digit in enumerate(high) if digit), None)
        if first is None or len(high) - first < depth:
            raise ValueError("high border does not determine normalization")
        out_width = width + bool(final) - first
        _width_fits(radix, out_width, max_bits)
        rows.append(
            CoprimeBorderRow(
                incoming,
                high[first : first + depth],
                tuple(reversed(low_digits)),
                out_width,
                zeros,
            )
        )
    return tuple(rows)


def coprime_border_certificate(
    source: int,
    radix: int,
    multiplier: int,
    tick: int,
    depth: int,
    *,
    max_bits: int,
    max_work: int,
) -> CoprimeBorderCertificate:
    """Issue exact-width candidate borders without acquiring the interior.

    Digits in each returned border are most-significant first. Every possible
    carry into the source suffix gets its own coupled row. Reject when the
    provided suffix cannot prove high normalization for every carry.
    """
    if any(
        type(v) is not int
        for v in (source, radix, multiplier, tick, depth, max_bits, max_work)
    ):
        raise TypeError("border parameters must be exact integers")
    if not (
        source > 0
        and 2 <= radix <= 256
        and 2 <= multiplier < radix
        and gcd(radix, multiplier) == 1
        and tick >= 0
        and 1 <= depth <= 32
        and max_bits > 0
        and max_work >= 0
    ):
        raise ValueError("unsupported coprime border domain")
    if source.bit_length() > max_bits:
        raise BlockContextBudgetExceeded("coprime border exceeds source bit cap")
    meter = _Work(max_work)
    bits = source.bit_length()
    meter.charge(_width_charge(bits))
    width = radix_width(source, radix)
    meter.charge(
        8 * (bits + radix.bit_length()) * (depth + 1)
        + 8 * radix.bit_length() * (multiplier + 1) * (depth + 2)
    )
    if width < 2 * depth:
        raise ValueError("source borders overlap")
    scale = radix**depth
    prefix = _digits(source // radix ** (width - depth), radix, depth)
    suffix = _digits(source % scale, radix, depth)
    rows = _border_rows(prefix, suffix, width, radix, multiplier, max_bits)
    return CoprimeBorderCertificate(
        source, radix, multiplier, tick, depth, width, rows, meter.used
    )


Border = tuple[tuple[int, ...], tuple[int, ...]]


@dataclass(frozen=True, slots=True)
class CoprimeBorderOrbit:
    """Finite all-carry closure, preserving paired border sets and width effects."""

    seed: int
    radix: int
    multiplier: int
    entry_tick: int
    entry_width: int
    depth: int
    minimum_gap: int
    max_bits: int
    phases: tuple[tuple[Border, ...], ...]
    width_changes: tuple[int, ...]
    cycle_start: int
    period: int
    work_used: int
    _binding: object = field(default=None, init=False, repr=False, compare=False)

    def _require_issued(self) -> tuple[int, ...]:
        binding = self._binding
        if not isinstance(binding, _OrbitBinding) or binding.values != _orbit_values(
            self
        ):
            raise ValueError("coprime border orbit is not source-issued")
        return binding.width_prefix

    def at(self, tick: int) -> tuple[tuple[Border, ...], int]:
        """Read a source-indexed set and width without expanding the orbit."""
        if type(tick) is not int or tick < self.entry_tick:
            raise ValueError("tick precedes authenticated border entry")
        prefix = self._require_issued()
        if tick.bit_length() > max(
            64, self.max_bits.bit_length() + len(self.phases).bit_length() + 2
        ):
            raise BlockContextBudgetExceeded("indexed tick exceeds query bound")
        offset = tick - self.entry_tick
        if offset < len(self.phases):
            width = self.entry_width + prefix[offset]
            _width_fits(self.radix, width, self.max_bits)
            return self.phases[offset], width
        count, remainder = divmod(offset - self.cycle_start, self.period)
        index = self.cycle_start + remainder
        cycle = prefix[self.cycle_start + self.period] - prefix[self.cycle_start]
        width = self.entry_width + prefix[index] + count * cycle
        _width_fits(self.radix, width, self.max_bits)
        return self.phases[index], width

    def physical_parity(self, tick: int) -> int:
        """Report clock parity independently of the semantic orbit period."""
        self._require_issued()
        if type(tick) is not int or tick < self.entry_tick:
            raise ValueError("tick precedes authenticated border entry")
        if tick.bit_length() > max(
            64, self.max_bits.bit_length() + len(self.phases).bit_length() + 2
        ):
            raise BlockContextBudgetExceeded("indexed tick exceeds query bound")
        return tick & 1


@dataclass(frozen=True, slots=True)
class _OrbitBinding:
    values: tuple[object, ...]
    width_prefix: tuple[int, ...]


def _orbit_values(orbit: CoprimeBorderOrbit) -> tuple[object, ...]:
    return (
        orbit.seed,
        orbit.radix,
        orbit.multiplier,
        orbit.entry_tick,
        orbit.entry_width,
        orbit.depth,
        orbit.minimum_gap,
        orbit.max_bits,
        orbit.phases,
        orbit.width_changes,
        orbit.cycle_start,
        orbit.period,
        orbit.work_used,
    )


def issue_coprime_border_orbit(
    seed: int,
    radix: int,
    multiplier: int,
    entry_tick: int,
    depth: int,
    *,
    max_bits: int,
    max_entry_steps: int,
    max_states: int,
    max_phases: int,
    max_work: int,
) -> CoprimeBorderOrbit:
    """Authenticate a finite seed entry and inductively close all carry states.

    The seed entry executes no stored occurrence table. Thereafter only finite
    ordered borders are explored. Every carry and phase is included, and no
    phase may shrink the source or lose its initially positive interior gap.
    """
    if any(
        type(v) is not int
        for v in (
            seed,
            radix,
            multiplier,
            entry_tick,
            depth,
            max_bits,
            max_entry_steps,
            max_states,
            max_phases,
            max_work,
        )
    ):
        raise TypeError("orbit parameters must be exact integers")
    if not (
        seed > 0
        and 2 <= radix <= 256
        and 2 <= multiplier < radix
        and gcd(radix, multiplier) == 1
        and 0 <= entry_tick <= max_entry_steps
        and 1 <= depth <= 32
        and max_bits > 0
        and max_states > 0
        and max_phases > 0
        and max_work >= 0
    ):
        raise ValueError("unsupported coprime orbit domain")
    if seed.bit_length() > max_bits:
        raise BlockContextBudgetExceeded("seed exceeds bit cap")
    meter = _Work(max_work)
    value = seed
    for _ in range(entry_tick):
        source = value
        reversed_value = 0
        while source:
            meter.charge(
                4
                * (
                    source.bit_length()
                    + reversed_value.bit_length()
                    + radix.bit_length()
                    + 1
                )
            )
            source, digit = divmod(source, radix)
            reversed_value = reversed_value * radix + digit
            if reversed_value.bit_length() > max_bits:
                raise BlockContextBudgetExceeded("reversed seed exceeds bit cap")
        meter.charge(4 * (reversed_value.bit_length() + multiplier.bit_length() + 1))
        value = multiplier * reversed_value
        if value.bit_length() > max_bits:
            raise BlockContextBudgetExceeded("seed entry exceeds bit cap")
    initial = coprime_border_certificate(
        value,
        radix,
        multiplier,
        entry_tick,
        depth,
        max_bits=max_bits,
        max_work=max_work - meter.used,
    )
    meter.charge(initial.work_used)
    minimum_gap = initial.source_width - 2 * depth
    if minimum_gap < 1:
        raise ValueError("border orbit requires a positive interior gap")
    meter.charge(8 * (value.bit_length() + radix.bit_length()) * (depth + 1))
    first = _digits(value // radix ** (initial.source_width - depth), radix, depth)
    last = _digits(value % radix**depth, radix, depth)
    states: tuple[Border, ...] = ((first, last),)
    phases: list[tuple[Border, ...]] = []
    changes: list[int] = []
    seen: dict[tuple[Border, ...], int] = {}
    representative_width = 2 * depth
    abstract_bits = (representative_width + 1) * radix.bit_length() + 1
    while True:
        key = states
        if key in seen:
            cycle_start = seen[key]
            meter.charge((len(changes) + 1) * (len(changes).bit_length() + 1))
            width_prefix = [0]
            for change in changes:
                width_prefix.append(width_prefix[-1] + change)
            result = CoprimeBorderOrbit(
                seed,
                radix,
                multiplier,
                entry_tick,
                initial.source_width,
                depth,
                minimum_gap,
                max_bits,
                tuple(phases),
                tuple(changes),
                cycle_start,
                len(phases) - cycle_start,
                meter.used,
            )
            object.__setattr__(
                result,
                "_binding",
                _OrbitBinding(_orbit_values(result), tuple(width_prefix)),
            )
            return result
        if len(phases) >= max_phases or len(states) > max_states:
            raise BlockContextBudgetExceeded("border closure exceeds finite guard")
        candidates = min(max_states, len(states) * multiplier)
        cost = len(states) * (
            8 * radix.bit_length() * (multiplier + 1) * (depth + 2) + 4 * depth + 4
        )
        cost += candidates * (candidates.bit_length() + 1) * (4 * depth + 4)
        meter.charge(cost)
        seen[key] = len(phases)
        phases.append(states)
        next_states: set[Border] = set()
        deltas: set[int] = set()
        for prefix, suffix in states:
            for row in _border_rows(
                prefix, suffix, representative_width, radix, multiplier, abstract_bits
            ):
                pattern = (row.prefix, row.suffix)
                if pattern not in next_states and len(next_states) >= max_states:
                    raise BlockContextBudgetExceeded("border closure exceeds state cap")
                next_states.add(pattern)
                deltas.add(row.width - representative_width)
        if len(deltas) != 1 or next(iter(deltas)) < 0:
            raise ValueError("border phase has ambiguous or shrinking width")
        changes.append(next(iter(deltas)))
        states = tuple(sorted(next_states))


def verify_coprime_border_orbit(
    candidate: CoprimeBorderOrbit,
    *,
    max_entry_steps: int,
    max_states: int,
    max_phases: int,
    max_work: int,
) -> None:
    """Recompute source entry and every all-carry edge before trusting a record."""
    if type(candidate) is not CoprimeBorderOrbit:
        raise TypeError("expected a coprime border orbit")
    if (
        type(max_phases) is not int
        or type(max_states) is not int
        or type(candidate.phases) is not tuple
        or len(candidate.phases) > max_phases
        or any(
            type(phase) is not tuple or len(phase) > max_states
            for phase in candidate.phases
        )
    ):
        raise ValueError("border orbit exceeds verification limits")
    checked = issue_coprime_border_orbit(
        candidate.seed,
        candidate.radix,
        candidate.multiplier,
        candidate.entry_tick,
        candidate.depth,
        max_bits=candidate.max_bits,
        max_entry_steps=max_entry_steps,
        max_states=max_states,
        max_phases=max_phases,
        max_work=max_work,
    )
    if checked != candidate:
        raise ValueError("coprime border orbit differs from source closure")


@dataclass(frozen=True, slots=True)
class CoprimeBorderCFSource:
    """A normalized physical source bounded by its all-carry border set.

    At ``tick``, the value being enclosed is the physical integer divided by
    ``radix ** (width - 1)``. The closure is an overapproximation: the bracket
    encloses every possible prefix and never selects an assumed physical row.
    """

    orbit: CoprimeBorderOrbit
    tick: int
    width: int
    max_entry_steps: int
    max_states: int
    max_phases: int
    max_work: int

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        orbit = self.orbit
        if type(orbit) is not CoprimeBorderOrbit:
            raise TypeError("expected a coprime border orbit")
        if (
            any(
                type(value) is not int
                for value in (
                    orbit.entry_tick,
                    orbit.depth,
                    orbit.radix,
                    orbit.max_bits,
                    orbit.work_used,
                )
            )
            or orbit.entry_tick < 0
            or not 1 <= orbit.depth <= 32
            or not 2 <= orbit.radix <= 256
            or orbit.max_bits < 1
            or orbit.work_used < 0
            or type(orbit.phases) is not tuple
        ):
            raise ValueError("invalid normalized border source")
        if any(
            type(value) is not int
            for value in (
                self.tick,
                self.width,
                self.max_entry_steps,
                self.max_states,
                self.max_phases,
                self.max_work,
                source_digits,
            )
        ):
            raise TypeError("normalized border parameters must be exact integers")
        if (
            self.tick < orbit.entry_tick
            or not 1 <= self.width <= orbit.max_bits
            or not 1 <= source_digits <= orbit.depth
            or self.max_entry_steps < 0
            or self.max_states < 1
            or self.max_phases < 1
            or self.max_work < 0
            or orbit.entry_tick > self.max_entry_steps
            or len(orbit.phases) > self.max_phases
        ):
            raise ValueError("invalid normalized border demand")
        # Preserve the source's recorded issuance charge even on warm reads.
        # Fund the bounded phase checks, index arithmetic and radix conversion
        # before consulting the issuer-bound orbit.
        readout_work = (
            4 * (len(orbit.phases) + 1)
            + 8 * (self.tick.bit_length() + self.width.bit_length() + 1)
            + 4 * self.max_states * source_digits * (orbit.radix.bit_length() + 1)
        )
        if orbit.work_used + readout_work > self.max_work:
            raise BlockContextBudgetExceeded("normalized border exceeds work cap")
        if any(
            type(phase) is not tuple or len(phase) > self.max_states
            for phase in orbit.phases
        ):
            raise ValueError("border orbit exceeds verification limits")
        borders, width = orbit.at(self.tick)
        if width != self.width:
            raise ValueError("normalized border width differs from source")
        prefixes: list[int] = []
        for prefix, _suffix in borders:
            value = 0
            for digit in prefix[:source_digits]:
                value = orbit.radix * value + digit
            prefixes.append(value)
        scale = orbit.radix ** (source_digits - 1)
        return Fraction(min(prefixes), scale), Fraction(max(prefixes) + 1, scale)
