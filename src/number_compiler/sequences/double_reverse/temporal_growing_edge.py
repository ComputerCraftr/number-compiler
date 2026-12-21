"""Finite conditional moving-edge action for a source-authenticated window.

This module only computes the local relation. A caller must authenticate its
input window and bind the result to that source before using it as authority.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class CarryRun:
    """One literal bit word repeated without expanding its occurrences."""

    word: int
    width: int
    count: int

    @classmethod
    def from_bits(cls, bits: bytes, count: int) -> CarryRun:
        value = 0
        for bit in bits:
            value = (value << 1) | bit
        return cls(value, len(bits), count)


@dataclass(frozen=True, slots=True)
class CarryStream:
    runs: tuple[CarryRun, ...]

    @property
    def length(self) -> int:
        return sum(run.width * run.count for run in self.runs)

    def bit(self, index: int) -> int:
        if type(index) is not int or index < 0:
            raise ValueError("invalid carry stream index")
        for run in self.runs:
            length = run.width * run.count
            if index < length:
                return (run.word >> (run.width - 1 - index % run.width)) & 1
            index -= length
        raise IndexError("carry stream index out of range")


@dataclass(frozen=True, slots=True)
class GrowingEdgeResult:
    tick: int
    edge: int
    states: frozenset[bytes]
    previous_states: frozenset[bytes]
    left: CarryStream
    right: CarryStream
    odd_tap: CarryStream
    local_steps: int
    work_units: int
    envelope_verified: bool
    certified_periods: int

    def common_prefix(self) -> bytes:
        """Digits fixed across all admitted exterior histories."""
        first = min(self.states)
        return bytes(
            d
            for i, d in enumerate(first)
            if all(s[: i + 1] == first[: i + 1] for s in self.states)
        )


def _advance(
    states: frozenset[bytes], tick: int, tap: int
) -> tuple[frozenset[bytes], int, int, int]:
    successors: set[bytes] = set()
    outputs: set[int] = set()
    births: set[int] = set()
    taps: set[int] = set()
    for row in states:
        if tick % 2 == 0:
            outputs.add(int(row[tap] >= 5))
            successors.add(
                bytes(
                    (2 * digit + (row[i - 1] >= 5 if i else 0)) % 10
                    for i, digit in enumerate(row)
                )
            )
            births.add(0)
        else:
            birth = int(row[0] >= 5)
            outputs.add(birth)
            taps.add(int(row[tap] >= 5))
            births.add(birth)
            for exterior in (0, 1):
                future = bytes(
                    (2 * digit + (row[i + 1] >= 5 if i + 1 < len(row) else exterior))
                    % 10
                    for i, digit in enumerate(row)
                )
                successors.add(bytes((1,)) + future[:-1] if birth else future)
    if len(outputs) != 1 or len(births) != 1 or len(taps) > 1:
        raise ValueError("moving-edge observation or birth is ambiguous")
    return (
        frozenset(successors),
        next(iter(outputs)),
        next(iter(births)),
        next(iter(taps), 0),
    )


def finite_growing_edge(
    states: frozenset[bytes],
    tick: int,
    edge: int,
    steps: int,
    *,
    max_work: int,
    tap: int = 4,
    max_states: int = 6,
) -> GrowingEdgeResult:
    """Advance an exact finite conditional relation, retaining a compact cycle.

    Exterior bits on odd physical ticks are universally quantified. Refuse
    whenever they change an observed carry or edge birth. The returned relation
    itself is not evidence that the input state belongs to any physical source.
    """
    if (
        type(states) is not frozenset
        or not states
        or type(max_states) is not int
        or not 1 <= max_states <= 256
        or len(states) > max_states
        or any(
            type(row) is not bytes
            or not 2 <= len(row) <= 8
            or len(row) != len(next(iter(states)))
            or any(d > 9 for d in row)
            for row in states
        )
        or type(tick) is not int
        or tick < 0
        or type(edge) is not int
        or type(steps) is not int
        or steps < 1
        or type(max_work) is not int
        or max_work < 0
        or type(tap) is not int
        or not 1 <= tap < len(next(iter(states)))
    ):
        raise ValueError("invalid growing-edge relation")
    initial = tick
    end = tick + steps
    left = bytearray()
    right = bytearray()
    odd_tap = bytearray()
    left_runs: list[CarryRun] = []
    right_runs: list[CarryRun] = []
    odd_tap_runs: list[CarryRun] = []
    previous = states
    local_steps = 0
    work_units = 0
    envelope_verified = False
    certified_periods = 0

    def checked_period(
        initial_states: frozenset[bytes],
    ) -> tuple[frozenset[bytes], bytes, bytes, bytes, int]:
        nonlocal work_units
        current = initial_states
        lbits = bytearray()
        rbits = bytearray()
        tbits = bytearray()
        births = 0
        for phase in range(28, 40):
            charge = len(current) * (1 if phase % 2 == 0 else 2)
            if work_units + charge > max_work:
                raise ValueError("moving-edge relation exceeds its work budget")
            work_units += charge
            current, bit, birth, tap_bit = _advance(current, phase, tap)
            if len(current) > max_states:
                raise ValueError("moving-edge relation exceeds its state budget")
            (rbits if phase % 2 == 0 else lbits).append(bit)
            if phase % 2:
                tbits.append(tap_bit)
            births += birth
        return current, bytes(lbits), bytes(rbits), bytes(tbits), births

    while tick < end:
        if tick == 28 and tap == 4 and end - tick >= 24:
            envelope = frozenset(bytes((1, 7, 7, 8, 1, 6, 7, d)) for d in (0, 1, 4, 5))
            if len(envelope) <= max_states and states <= envelope:
                closure = checked_period(envelope)
                entry = checked_period(states)
                fixed = checked_period(closure[0])
                if not (
                    closure[0] <= envelope
                    and entry == closure
                    and fixed == closure
                    and closure[4] == 3
                ):
                    raise ValueError("moving-edge envelope failed closure")
                envelope_verified = True
                periods = (end - tick) // 12
                certified_periods = periods
                # Leave one full period for the exact previous-state output.
                repetitions = periods - 1
                if repetitions:
                    if left:
                        left_runs.append(CarryRun.from_bits(bytes(left), 1))
                    if right:
                        right_runs.append(CarryRun.from_bits(bytes(right), 1))
                    if odd_tap:
                        odd_tap_runs.append(CarryRun.from_bits(bytes(odd_tap), 1))
                    left_runs.append(CarryRun.from_bits(closure[1], repetitions))
                    right_runs.append(CarryRun.from_bits(closure[2], repetitions))
                    odd_tap_runs.append(CarryRun.from_bits(closure[3], repetitions))
                    left.clear()
                    right.clear()
                    odd_tap.clear()
                    states = closure[0]
                    edge -= closure[4] * repetitions
                    tick += 12 * repetitions
                    continue
        if local_steps >= 512:
            raise ValueError("moving-edge relation exceeds its step budget")
        charge = len(states) * (1 if tick % 2 == 0 else 2)
        if work_units + charge > max_work:
            raise ValueError("moving-edge relation exceeds its work budget")
        work_units += charge
        previous = states
        states, bit, birth, tap_bit = _advance(states, tick, tap)
        if len(states) > max_states:
            raise ValueError("moving-edge relation exceeds its state budget")
        (right if tick % 2 == 0 else left).append(bit)
        if tick % 2:
            odd_tap.append(tap_bit)
        edge -= birth
        tick += 1
        local_steps += 1
    if left:
        left_runs.append(CarryRun.from_bits(bytes(left), 1))
    if right:
        right_runs.append(CarryRun.from_bits(bytes(right), 1))
    if odd_tap:
        odd_tap_runs.append(CarryRun.from_bits(bytes(odd_tap), 1))
    return GrowingEdgeResult(
        initial + steps,
        edge,
        states,
        previous,
        CarryStream(tuple(left_runs)),
        CarryStream(tuple(right_runs)),
        CarryStream(tuple(odd_tap_runs)),
        local_steps,
        work_units,
        envelope_verified,
        certified_periods,
    )
