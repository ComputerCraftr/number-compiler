"""Source-checked symbolic run actions for a binary four-tick return."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import groupby

from number_compiler.sequences.reverse_add.admission.binary_phase import (
    binary_run_residue,
    iter_binary_digits,
)

# MSB-first runs (bit, coefficient of k, constant); all run lengths are
# positive for every k at or beyond the checked source threshold.
Run = tuple[int, int, int]
_MAX_RUNS = 64
# Four retained phases, temporary aligned streams and output worklists.
CORE_CERTIFICATE_NODES = 4096


def normalize_binary_runs(runs: list[Run], minimum: int) -> tuple[Run, ...] | None:
    """Coalesce only runs positive throughout the admitted affine domain."""
    out: list[Run] = []
    for bit, a, b in runs:
        if a == 0 and b == 0:
            continue
        if bit not in (0, 1) or a < 0 or a * minimum + b <= 0:
            return None
        if out and out[-1][0] == bit:
            old = out.pop()
            out.append((bit, old[1] + a, old[2] + b))
        else:
            out.append((bit, a, b))
            if len(out) > _MAX_RUNS:
                return None
    return tuple(out)


def step_binary_runs(source: tuple[Run, ...], minimum: int) -> tuple[Run, ...] | None:
    """Apply one exact ordered ripple addition for every k >= minimum."""
    left, right = list(reversed(source)), list(source)
    li = ri = 0
    la, lb = left[0][1:]
    ra, rb = right[0][1:]
    carry = 0
    output: list[Run] = []
    while li < len(left) and ri < len(right):
        delta_a, delta_b = la - ra, lb - rb
        if delta_a >= 0 and delta_a * minimum + delta_b >= 0:
            a, b = ra, rb
        elif delta_a <= 0 and delta_a * minimum + delta_b <= 0:
            a, b = la, lb
        else:
            return None
        if a * minimum + b <= 0:
            return None
        total = left[li][0] + right[ri][0] + carry
        output.append((total & 1, 0, 1))
        carry = total // 2
        stable = left[li][0] + right[ri][0] + carry
        output.append((stable & 1, a, b - 1))
        if len(output) > 4 * _MAX_RUNS:
            return None
        carry = stable // 2
        la, lb, ra, rb = la - a, lb - b, ra - a, rb - b
        if la == 0 and lb == 0:
            li += 1
            if li < len(left):
                la, lb = left[li][1:]
        elif la * minimum + lb <= 0:
            return None
        if ra == 0 and rb == 0:
            ri += 1
            if ri < len(right):
                ra, rb = right[ri][1:]
        elif ra * minimum + rb <= 0:
            return None
    if li != len(left) or ri != len(right):
        return None
    if carry:
        output.append((carry, 0, 1))
    return normalize_binary_runs(list(reversed(output)), minimum)


def _initial(core: tuple[int, ...], extra: int, minimum: int) -> tuple[Run, ...] | None:
    runs: list[Run] = [(1, 0, 1), (0, 0, 1), (1, 1, extra)]
    runs.extend((bit, 0, sum(1 for _ in group)) for bit, group in groupby(core))
    runs.append((0, 1, extra))
    return normalize_binary_runs(runs, minimum)


def certify(core: tuple[int, ...]) -> tuple[tuple[Run, ...], ...] | None:
    """Check both ordered two-step halves and the exact growing return."""
    if (
        not core
        or len(core) > 256
        or any(type(bit) is not int or bit not in (0, 1) for bit in core)
    ):
        return None
    minimum = len(core) + 3
    first = _initial(core, 0, minimum)
    target = _initial(core, 1, minimum)
    if first is None or target is None:
        return None
    phases = [first]
    for _ in range(4):
        next_phase = step_binary_runs(phases[-1], minimum)
        if next_phase is None:
            return None
        phases.append(next_phase)
    if phases[4] != target:
        return None
    return tuple(phases[:4])


def _encode_phases(phases: tuple[tuple[Run, ...], ...]) -> bytes:
    """Pack the small proof descriptor as one immutable scheduler atom."""
    result = bytearray()
    for runs in phases:
        result.extend(len(runs).to_bytes(2, "big"))
        for bit, a, b in runs:
            if not -32768 <= a <= 32767 or not -32768 <= b <= 32767:
                raise ValueError("binary core run coefficient exceeds bound")
            result.append(bit)
            result.extend(a.to_bytes(2, "big", signed=True))
            result.extend(b.to_bytes(2, "big", signed=True))
    return bytes(result)


def _phase_runs(encoded: bytes, phase: int) -> tuple[Run, ...]:
    offset = 0
    for index in range(4):
        count = int.from_bytes(encoded[offset : offset + 2], "big")
        offset += 2
        end = offset + 5 * count
        if index == phase:
            return tuple(
                (
                    encoded[i],
                    int.from_bytes(encoded[i + 1 : i + 3], "big", signed=True),
                    int.from_bytes(encoded[i + 3 : i + 5], "big", signed=True),
                )
                for i in range(offset, end, 5)
            )
        offset = end
    raise AssertionError("binary core phase is out of range")


@dataclass(frozen=True, slots=True)
class BinaryCorePhase:
    """An exact finite core plus its independently checked ordered response."""

    core: bytes
    k: int
    phase: int
    phases: bytes

    def __post_init__(self) -> None:
        if (
            type(self.core) is not bytes
            or type(self.k) is not int
            or self.k < len(self.core) + 3
            or type(self.phase) is not int
            or not 0 <= self.phase < 4
            or type(self.phases) is not bytes
        ):
            raise ValueError("invalid source-bound binary core phase")
        checked = certify(tuple(self.core))
        if checked is None or _encode_phases(checked) != self.phases:
            raise ValueError("invalid source-bound binary core phase")

    def jump(self, steps: int) -> BinaryCorePhase:
        if type(steps) is not int or steps < 0:
            raise ValueError("invalid binary action extent")
        q, phase = divmod(self.phase + steps, 4)
        return BinaryCorePhase(self.core, self.k + q, phase, self.phases)

    def runs(self) -> tuple[tuple[int, int], ...]:
        return tuple(
            (bit, a * self.k + b) for bit, a, b in _phase_runs(self.phases, self.phase)
        )

    @property
    def retained_words(self) -> int:
        """Bound retained source bytes and all four checked run tables."""
        return (
            8
            + (len(self.core) + len(self.phases) + 7) // 8
            + (self.k.bit_length() + 63) // 64
        )

    @property
    def width(self) -> int:
        return sum(length for _, length in self.runs())

    def digit(self, position: int) -> int:
        if type(position) is not int or not 0 <= position < self.width:
            raise IndexError(position)
        for bit, length in reversed(self.runs()):
            if position < length:
                return bit
            position -= length
        raise AssertionError("binary core phase width mismatch")

    def iter_digits(self) -> Iterator[int]:
        return iter_binary_digits(self.runs())

    def residue(self, modulus: int) -> int:
        return binary_run_residue(self.runs(), modulus)


def binary_run_boundaries(value: int) -> tuple[str, int, int] | None:
    """Locate the leading ones after 10 and the trailing zeros."""
    if type(value) is not int or value <= 0:
        return None
    bits = bin(value)[2:]
    if not bits.startswith("101"):
        return None
    start = 2
    end = start
    while end < len(bits) and bits[end] == "1":
        end += 1
    zeros = len(bits) - len(bits.rstrip("0"))
    return bits, end, zeros


def core_candidate(value: int) -> tuple[str, int] | None:
    """Select a bounded physical core without asserting a return law."""
    bounds = binary_run_boundaries(value)
    if bounds is None:
        return None
    bits, end, zeros = bounds
    start = 2
    run = min(end - start, zeros)
    k = run
    if k < 2 or len(bits) - start - 2 * run < 1:
        return None
    core = bits[start + run : len(bits) - run]
    if len(core) > 256 or k < len(core) + 3:
        return None
    return core, k


def recognize_core(value: int) -> BinaryCorePhase | None:
    """Authenticate one exact phase-zero physical word and its core law."""
    candidate = core_candidate(value)
    if candidate is None:
        return None
    core_text, k = candidate
    core = tuple(int(bit) for bit in core_text)
    phases = certify(core)
    if phases is None:
        return None
    return BinaryCorePhase(bytes(core), k, 0, _encode_phases(phases))
