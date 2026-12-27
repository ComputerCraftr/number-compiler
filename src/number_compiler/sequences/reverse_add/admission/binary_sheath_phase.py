"""Bounded source-checked cycles of asymmetric binary sheath actions."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import groupby

from number_compiler.arithmetic.fields.bit_reversal import reverse_dense_bits
from number_compiler.sequences.reverse_add.admission.binary_core_phase import (
    Run,
    binary_run_boundaries,
    normalize_binary_runs,
    step_binary_runs,
)
from number_compiler.sequences.reverse_add.admission.binary_phase import (
    binary_run_residue,
    iter_binary_digits,
)

State = tuple[bytes, int, int, bytes]
_MAX_STATES = 16
_MAX_CELLS = 256


def _constant_runs(bits: bytes) -> list[Run]:
    return [(bit, 0, sum(1 for _ in group)) for bit, group in groupby(bits)]


def _number(bits: bytes) -> int:
    return int(bits.translate(bytes.maketrans(b"\0\1", b"01")), 2)


def _bits(value: int, width: int) -> bytes:
    return bytes(int(bit) for bit in f"{value:0{width}b}")


def _candidate_two_edges(
    core: bytes, difference: int
) -> tuple[State, bytes, int, bytes] | None:
    """Screen bounded fixed-width C/S values before proving a cycle."""
    width = len(core)
    if (
        not 1 <= width <= _MAX_CELLS
        or type(difference) is not int
        or difference < 0
        or width + difference > _MAX_CELLS - 2
        or any(bit not in (0, 1) for bit in core)
    ):
        return None
    value = _number(core)
    c = (
        ((value - (1 << width)) << difference)
        + 4 * reverse_dense_bits(value, width)
        + 3
    )
    if not 0 <= c < 1 << (width + 2):
        return None
    c_bits = _bits(c, width + 2)
    s = c + (reverse_dense_bits(c, width + 2) << difference) + 1
    s_width = width + difference + 2
    if not 0 <= s < 1 << s_width:
        return None
    s_bits = _bits(s, s_width)
    leading = len(s_bits) - len(s_bits.lstrip(b"\1"))
    trailing = len(s_bits) - len(s_bits.rstrip(b"\0"))
    remaining = s_bits[leading : len(s_bits) - trailing if trailing else None]
    next_difference = 1 + trailing - leading
    if not remaining or next_difference < 0:
        return None
    delta = leading - 1
    return (core, difference, delta, c_bits), remaining, next_difference, s_bits


def _checked_ordered_edges(state: State, s_bits: bytes, minimum: int) -> bool:
    """Check both ordered edges for the full admitted source domain."""
    core, difference, _delta, c_bits = state
    # Verify ordered affine runs for every k at or above this source bound.
    threshold = max(3, minimum)
    first = normalize_binary_runs(
        [(1, 0, 1), (0, 0, 1), (1, 1, 0), *_constant_runs(core), (0, 1, difference)], 3
    )
    middle = normalize_binary_runs(
        [
            (1, 0, 2),
            (0, 1, difference - 2),
            *_constant_runs(c_bits),
            (1, 1, -2),
            (0, 0, 1),
            (1, 0, 1),
        ],
        threshold,
    )
    last = normalize_binary_runs(
        [(1, 0, 1), (0, 0, 1), (1, 1, -1), *_constant_runs(s_bits), (0, 1, 0)], 3
    )
    if first is None or middle is None or last is None:
        return False
    if (
        step_binary_runs(first, threshold) != middle
        or step_binary_runs(middle, threshold) != last
    ):
        return False
    # The affine runs k-2 are empty at the boundary k=2. Check that
    # bounded physical boundary independently instead of extrapolating it.
    core_word = "".join(str(bit) for bit in core)
    c_word = "".join(str(bit) for bit in c_bits)
    s_word = "".join(str(bit) for bit in s_bits)
    source = int("10" + "11" + core_word + "0" * (2 + difference), 2)
    first_literal = source + reverse_dense_bits(source, source.bit_length())
    if first_literal != int("11" + "0" * difference + c_word + "01", 2):
        return False
    second_literal = first_literal + reverse_dense_bits(
        first_literal, first_literal.bit_length()
    )
    if second_literal != int("101" + s_word + "00", 2):
        return False
    return True


def _encode(states: tuple[State, ...], minimum: int) -> bytes:
    out = bytearray((len(states),))
    out.extend(minimum.to_bytes(2, "big"))
    for core, difference, delta, c_bits in states:
        out.extend(len(core).to_bytes(2, "big"))
        out.extend(difference.to_bytes(2, "big"))
        out.extend(delta.to_bytes(2, "big", signed=True))
        out.extend(core)
        out.extend(c_bits)
    return bytes(out)


def _decode(encoded: bytes) -> tuple[int, tuple[State, ...]]:
    if len(encoded) < 3 or not 1 <= encoded[0] <= _MAX_STATES:
        raise ValueError("invalid binary sheath descriptor")
    states: list[State] = []
    minimum = int.from_bytes(encoded[1:3], "big")
    pos = 3
    for _ in range(encoded[0]):
        if pos + 6 > len(encoded):
            raise ValueError("invalid binary sheath descriptor")
        width = int.from_bytes(encoded[pos : pos + 2], "big")
        difference = int.from_bytes(encoded[pos + 2 : pos + 4], "big")
        delta = int.from_bytes(encoded[pos + 4 : pos + 6], "big", signed=True)
        pos += 6
        end = pos + 2 * width + 2
        if not 1 <= width <= _MAX_CELLS or end > len(encoded):
            raise ValueError("invalid binary sheath descriptor")
        states.append(
            (encoded[pos : pos + width], difference, delta, encoded[pos + width : end])
        )
        pos = end
    if pos != len(encoded):
        raise ValueError("invalid binary sheath descriptor")
    return minimum, tuple(states)


def certify_sheath(core: bytes, difference: int, minimum: int) -> bytes | None:
    """Accept only an exact bounded cycle returning to its original core."""
    if (
        type(core) is not bytes
        or type(difference) is not int
        or type(minimum) is not int
        or not 2 <= minimum <= 65535
    ):
        return None
    states: list[State] = []
    proofs: list[tuple[State, bytes, int]] = []
    first = (core, difference)
    current = first
    seen: set[tuple[bytes, int]] = set()
    for _ in range(_MAX_STATES + 1):
        if current in seen:
            if current != first or sum(state[2] for state in states) < 0:
                return None
            if not all(_checked_ordered_edges(*proof) for proof in proofs):
                return None
            return _encode(tuple(states), minimum)
        if len(states) == _MAX_STATES:
            return None
        seen.add(current)
        current_minimum = minimum + sum(state[2] for state in states)
        if current_minimum < 2:
            return None
        edge = _candidate_two_edges(*current)
        if edge is None:
            return None
        state, next_core, next_difference, s_bits = edge
        states.append(state)
        proofs.append((state, s_bits, current_minimum))
        current = next_core, next_difference
    return None


@dataclass(frozen=True, slots=True)
class BinarySheathPhase:
    """Checked ordered source cycle, current physical run and parity."""

    certificate: bytes
    k: int
    state: int
    phase: int

    def __post_init__(self) -> None:
        if (
            type(self.certificate) is not bytes
            or type(self.k) is not int
            or type(self.state) is not int
            or type(self.phase) is not int
        ):
            raise ValueError("invalid binary sheath phase")
        minimum, states = _decode(self.certificate)
        if not 0 <= self.state < len(states) or self.phase not in (0, 1):
            raise ValueError("invalid binary sheath phase")
        if certify_sheath(states[0][0], states[0][1], minimum) != self.certificate:
            raise ValueError("invalid binary sheath certificate")
        minimum_at_state = minimum + sum(state[2] for state in states[: self.state])
        if self.k < minimum_at_state:
            raise ValueError("binary sheath source threshold failed")
        offset = 0
        for i in range(len(states)):
            if self.k + offset < 2:
                raise ValueError("binary sheath width guard failed")
            offset += states[(self.state + i) % len(states)][2]
        if offset < 0 or self.k + offset < 2:
            raise ValueError("binary sheath cycle does not remain admitted")

    def jump(self, steps: int) -> BinarySheathPhase:
        if type(steps) is not int or steps < 0:
            raise ValueError("invalid binary action extent")
        _, states = _decode(self.certificate)
        k, state, phase = self.k, self.state, self.phase
        if phase and steps:
            k += states[state][2]
            state = (state + 1) % len(states)
            phase = 0
            steps -= 1
        pairs, tail = divmod(steps, 2)
        cycles, remainder = divmod(pairs, len(states))
        k += cycles * sum(item[2] for item in states)
        for _ in range(remainder):
            k += states[state][2]
            state = (state + 1) % len(states)
        return BinarySheathPhase(self.certificate, k, state, phase + tail)

    def runs(self) -> tuple[tuple[int, int], ...]:
        _, states = _decode(self.certificate)
        core, difference, _, c_bits = states[self.state]
        if self.phase == 0:
            runs = [(1, 1), (0, 1), (1, self.k)]
            runs.extend((bit, len(tuple(group))) for bit, group in groupby(core))
            runs.append((0, self.k + difference))
        else:
            runs = [(1, 2), (0, self.k + difference - 2)]
            runs.extend((bit, len(tuple(group))) for bit, group in groupby(c_bits))
            runs.extend(((1, self.k - 2), (0, 1), (1, 1)))
        out: list[tuple[int, int]] = []
        for bit, count in runs:
            if count == 0:
                continue
            if out and out[-1][0] == bit:
                previous = out.pop()
                out.append((bit, previous[1] + count))
            else:
                out.append((bit, count))
        return tuple(out)

    @property
    def retained_words(self) -> int:
        return 8 + (len(self.certificate) + 7) // 8 + (self.k.bit_length() + 63) // 64

    @property
    def width(self) -> int:
        return sum(count for _, count in self.runs())

    def digit(self, position: int) -> int:
        if type(position) is not int or not 0 <= position < self.width:
            raise IndexError(position)
        for bit, count in reversed(self.runs()):
            if position < count:
                return bit
            position -= count
        raise AssertionError("binary sheath width mismatch")

    def iter_digits(self) -> Iterator[int]:
        return iter_binary_digits(self.runs())

    def residue(self, modulus: int) -> int:
        return binary_run_residue(self.runs(), modulus)


def sheath_candidate(value: int) -> tuple[bytes, int, int] | None:
    """Extract an exact source of form 10 1^k M 0^(k+d)."""
    bounds = binary_run_boundaries(value)
    if bounds is None:
        return None
    bits, stop, zeros = bounds
    k = stop - 2
    if k < 2 or zeros < k or stop >= len(bits) - zeros:
        return None
    core_text = bits[stop : len(bits) - zeros]
    difference = zeros - k
    if len(core_text) + difference > _MAX_CELLS - 2:
        return None
    return bytes(int(bit) for bit in core_text), k, difference


def recognize_sheath(value: int) -> BinarySheathPhase | None:
    candidate = sheath_candidate(value)
    if candidate is None:
        return None
    core, k, difference = candidate
    encoded = certify_sheath(core, difference, k)
    if encoded is None:
        return None
    try:
        return BinarySheathPhase(encoded, k, 0, 0)
    except ValueError:
        return None
