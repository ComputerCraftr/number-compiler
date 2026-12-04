"""The reduced Cartier digit action for the seed-one XOR octal orbit."""

from __future__ import annotations

from collections.abc import Callable, Hashable
from dataclasses import dataclass
from typing import TypeVar

from number_compiler.resources.ledger import ResourceLedger

# The numerator coefficients are three-bit vectors and the denominator is
# over F_2. Indices are time first, then units-first octal position.
_INITIAL: tuple[tuple[int, int, int], ...] = (
    (0, 0, 5),
    (1, 0, 7),
    (1, 1, 1),
    (2, 1, 2),
    (2, 2, 4),
    (3, 1, 2),
    (3, 2, 1),
)
_DENOMINATOR = ((0, 0), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2))

# The issuer creates 89 polynomial states, 388 monomials and 356 edges.
# The caller reserves this upper bound before compilation, then retains the
# smaller charge for the immutable output and transition arrays.
CARTIER_ADMISSION_NODES = 4096
CARTIER_RETAINED_NODES = 534
_SECTION_TRANSITIONS = "xor_rev8_cartier_section_transitions"
_BAND_DIGITS = "xor_rev8_cartier_band_digits"
SectionPolynomial = tuple[tuple[int, int, int], ...]
_Section = TypeVar("_Section", bound=Hashable)


def _section(
    polynomial: SectionPolynomial,
    time_bit: int,
    position_bit: int,
    denominator: tuple[tuple[int, int], ...] = _DENOMINATOR,
) -> SectionPolynomial:
    coefficients: dict[tuple[int, int], int] = {}
    for time, position, digit in polynomial:
        for q_time, q_position in denominator:
            t, p = time + q_time, position + q_position
            if t % 2 == time_bit and p % 2 == position_bit:
                cell = t // 2, p // 2
                coefficients[cell] = coefficients.get(cell, 0) ^ digit
    return tuple(
        (time, position, digit)
        for (time, position), digit in sorted(coefficients.items())
        if digit
    )


def _constant(polynomial: SectionPolynomial) -> int:
    return polynomial[0][2] if polynomial and polynomial[0][:2] == (0, 0) else 0


def _ordered_sections(
    time: int,
    start: int,
    count: int,
    root: _Section,
    advance: Callable[[_Section, int, int], _Section],
    output: Callable[[_Section], int],
    ledger: ResourceLedger,
    fast_tail: Callable[[int, tuple[_Section, ...]], tuple[_Section, ...]]
    | None = None,
) -> tuple[int, ...]:
    positions = list(range(start, start + count))
    states = [root] * count
    while time or any(positions):
        if time and not any(positions):
            if fast_tail is not None and time.bit_length() >= 32:
                return tuple(map(output, fast_tail(time, tuple(states))))
            # Once all spatial coordinates have reached zero, advance each
            # distinct section once per time bit, rather than revisiting every
            # requested digit. Preserve the mapping to every original slot.
            origins = tuple(states)
            descendants = {state: state for state in origins}
            while time:
                following = {
                    state: advance(state, time & 1, 0)
                    for state in set(descendants.values())
                }
                descendants = {
                    origin: following[state] for origin, state in descendants.items()
                }
                ledger.bump(_SECTION_TRANSITIONS, len(following))
                time >>= 1
            return tuple(output(descendants[state]) for state in origins)
        time_bit = time & 1
        sections: dict[tuple[_Section, int], _Section] = {}
        for i, (state, position) in enumerate(zip(states, positions, strict=True)):
            bit = position & 1
            key = state, bit
            target = sections.get(key)
            if target is None:
                target = advance(state, time_bit, bit)
                sections[key] = target
            states[i] = target
            positions[i] = position >> 1
        ledger.bump(_SECTION_TRANSITIONS, len(sections))
        time >>= 1
    return tuple(map(output, states))


def _compiled_time_tail(
    time: int,
    states: tuple[int, ...],
    transitions: tuple[tuple[int, int, int, int], ...],
    ledger: ResourceLedger,
) -> tuple[int, ...]:
    """Compose the zero-position sections on the already-issued finite graph."""
    origins = bytes(dict.fromkeys(states))
    descendants = origins
    tables = tuple(
        bytes([row[2 * bit] for row in transitions] + [0] * (256 - len(transitions)))
        for bit in (0, 1)
    )
    sections = 0
    while time:
        sections += len(set(descendants))
        descendants = descendants.translate(tables[time & 1])
        time >>= 1
    ledger.bump(_SECTION_TRANSITIONS, sections)
    resolved = dict(zip(origins, descendants, strict=True))
    return tuple(resolved[state] for state in states)


def compile_cartier_sections(
    roots: tuple[SectionPolynomial, ...],
    denominator: tuple[tuple[int, int], ...],
    state_limit: int,
) -> tuple[tuple[tuple[int, int, int, int], ...], tuple[int, ...], tuple[int, ...]]:
    """Close the four Cartesian sections and retain an ordered graph."""
    states = list(dict.fromkeys(roots))
    if len(states) > state_limit:
        raise ArithmeticError("xor2rev8 Cartier graph has too many entry roots")
    identities = {state: i for i, state in enumerate(states)}
    transitions: list[tuple[int, int, int, int]] = []
    outputs: list[int] = []
    cursor = 0
    while cursor < len(states):
        polynomial = states[cursor]
        outputs.append(_constant(polynomial))
        row: list[int] = []
        for time_bit in (0, 1):
            for position_bit in (0, 1):
                following = _section(polynomial, time_bit, position_bit, denominator)
                target = identities.get(following)
                if target is None:
                    target = len(states)
                    if target >= state_limit:
                        raise ArithmeticError(
                            "xor2rev8 Cartier graph exceeded its checked closure"
                        )
                    states.append(following)
                    identities[following] = target
                row.append(target)
        transitions.append((row[0], row[1], row[2], row[3]))
        cursor += 1
    return tuple(transitions), tuple(outputs), tuple(identities[root] for root in roots)


def _compile_graph() -> tuple[tuple[tuple[int, int, int, int], ...], tuple[int, ...]]:
    transitions, outputs, _ = compile_cartier_sections((_INITIAL,), _DENOMINATOR, 89)
    if len(transitions) != 89:
        raise ArithmeticError("xor2rev8 Cartier graph has the wrong closure")
    return transitions, outputs


def _natural(value: int, name: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return value


def cartier_bit_length(seed: int, index: int) -> int:
    """Return an admitted orbit width before constructing its section graph."""
    if type(seed) is not int or seed not in (1, 3):
        raise ValueError("Cartier orbit requires seed 1 or 3")
    generation = _natural(index, "index") + (seed == 3)
    if generation < 2:
        return 1 if generation == 0 else 2
    if generation == 2:
        return 3
    # The width increases by one octal column at each subsequent tick
    # and the leading digit is exactly 1 throughout the admitted orbit.
    return 3 * (generation - 2) + 1


@dataclass(frozen=True, slots=True)
class CartierSource:
    """A source-bound graph for seed one or its next term, seed three."""

    seed: int
    transitions: tuple[tuple[int, int, int, int], ...]
    outputs: tuple[int, ...]

    def binding(self) -> tuple[object, ...]:
        return self.seed, self.transitions, self.outputs

    @property
    def retained_nodes(self) -> int:
        return CARTIER_RETAINED_NODES if self.transitions else 3

    def band_nodes(self, count: int) -> int:
        if self.transitions:
            return 6 * count + 356
        # Two planes of old/new numerators plus current section keys.
        # A reduced numerator has at most (4 + 1) * (2 + 1) cells.
        return 96 * min(64, count) + 2 * count + 64

    def bit_length(self, index: int) -> int:
        """Return the exact bit width without materializing the physical row."""
        return cartier_bit_length(self.seed, index)

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        """Read units-first octal digits using shared Cartier prefix sections."""
        index = _natural(index, "index")
        start = _natural(start, "digit coordinate")
        if type(count) is not int or not 1 <= count <= 4096:
            raise ValueError("digit-band width must be between 1 and 4096")
        if type(ledger) is not ResourceLedger:
            raise TypeError("Cartier demand requires its resource ledger")
        generation = index + (self.seed == 3)
        if generation < 2:
            startup = (1, 3)
            ledger.bump(_BAND_DIGITS, count)
            return tuple(
                startup[generation] if start + j == 0 else 0 for j in range(count)
            )
        width = generation - 1
        active = min(count, max(0, width - start))
        if active == 0:
            ledger.bump(_BAND_DIGITS, count)
            return (0,) * count

        time = generation - 2
        if self.transitions:
            digits = _ordered_sections(
                time,
                start,
                active,
                0,
                lambda state, t, p: self.transitions[state][2 * t + p],
                self.outputs.__getitem__,
                ledger,
                lambda time, states: _compiled_time_tail(
                    time, states, self.transitions, ledger
                ),
            )
        else:
            digits = _ordered_sections(
                time, start, active, _INITIAL, _section, _constant, ledger
            )
        ledger.bump(_BAND_DIGITS, count)
        return digits + (0,) * (count - active)


def issue_cartier(seed: int, *, compiled: bool = True) -> CartierSource | None:
    """Issue the finite, source-specific response for seeds one and three."""
    if type(seed) is not int or seed not in (1, 3):
        return None
    transitions, outputs = _compile_graph() if compiled else ((), ())
    return CartierSource(seed, transitions, outputs)
