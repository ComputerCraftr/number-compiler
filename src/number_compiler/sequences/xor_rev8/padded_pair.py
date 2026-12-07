"""Source-bound fixed-width paired transfer for doubled XOR reversal."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import ResourceLedger

_BAND_DIGITS = "xor_rev8_padded_pair_band_digits"
_SOURCE_DIGITS = "xor_rev8_padded_pair_source_digits"
_ENTRY_ROTOR_COLUMNS = "xor_rev8_padded_entry_rotor_columns"


@dataclass(frozen=True, slots=True)
class PaddedPairSource:
    seed: int
    width: int
    frame: tuple[int, ...]

    def binding(self) -> tuple[object, ...]:
        return self.seed, self.width, self.frame

    @property
    def retained_nodes(self) -> int:
        return len(self.frame) + 2

    def emitted(self, position: int, phase: int) -> int:
        def digit(index: int) -> int:
            return self.frame[index] if 0 <= index < len(self.frame) else 0

        def triad(index: int) -> tuple[int, int, int]:
            left, right = digit(index), digit(index + 1)
            a, c, b = left & 1, (left >> 2) & 1, (right >> 1) & 1
            for _ in range(phase):
                a, c, b = a ^ b, c ^ a, b ^ c
            return a, c, b

        a, c, _ = triad(position)
        return a + 4 * c + 2 * triad(position - 1)[2]

    def digit_at(self, index: int, position: int) -> int:
        pairs, odd = divmod(index, 2)
        phase = 0 if not pairs else 1 + (pairs - 1) % 3
        if position < 0 or position >= self.width:
            return 0
        high = self.emitted(self.width - 1 - position, phase)
        if not odd:
            return high
        low = (
            2 * self.emitted(position, phase) + (self.emitted(position - 1, phase) >= 4)
        ) % 8
        return high ^ low

    def bit_length(self, index: int) -> int:
        return 3 * (self.width - 1) + self.digit_at(index, self.width - 1).bit_length()

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        result = tuple(
            self.digit_at(index, position) for position in range(start, start + count)
        )
        ledger.bump(_BAND_DIGITS, count)
        return result


@dataclass(frozen=True, slots=True)
class PaddedEntrySource(PaddedPairSource):
    """Two source-issued physical steps followed by a normalized closed frame."""

    successor: PaddedPairSource | None

    def binding(self) -> tuple[object, ...]:
        next_binding = None if self.successor is None else self.successor.binding()
        return (*PaddedPairSource.binding(self), next_binding)

    @property
    def retained_nodes(self) -> int:
        next_nodes = 0 if self.successor is None else self.successor.retained_nodes
        return len(self.frame) + 3 + next_nodes

    def bit_length(self, index: int) -> int:
        if index < 2:
            return PaddedPairSource.bit_length(self, index)
        return 0 if self.successor is None else self.successor.bit_length(index - 2)

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        if index < 2:
            return PaddedPairSource.band(self, index, start, count, ledger)
        if self.successor is None:
            ledger.bump(_BAND_DIGITS, count)
            return (0,) * count
        return self.successor.band(index - 2, start, count, ledger)


def _issue_padded_entry(
    source: PaddedPairSource, padding: int, max_state_bits: int, ledger: ResourceLedger
) -> PaddedEntrySource | None:
    """Normalize the two-step output before testing its successor frame."""
    head = source.frame
    ledger.bump(_ENTRY_ROTOR_COLUMNS, len(head) + 1)
    # A separated low zero region fixes the first physical width. The paired
    # rotor may add one high digit, while its occupied head extends by at
    # most one digit into the original zero padding.
    initial = [int(bool(head[0] & 2))]
    initial.extend(source.emitted(position, 1) for position in range(len(head) + 1))
    start = next((i for i, digit in enumerate(initial) if digit), len(initial))
    if start == len(initial):
        successor = None
    else:
        end = len(initial)
        while initial[end - 1] == 0:
            end -= 1
        # Trim high zeroes before choosing the next reflection origin. Low
        # zeroes stay represented by the successor's physical padding.
        next_width = padding - 1 + len(initial) - start
        frame = tuple(initial[start:end])
        if (
            next_width < 2 * len(frame) + 8
            or frame[0] & 2
            or (frame[0] == 5 and len(frame) > 1 and frame[1] & 2)
        ):
            return None
        successor = PaddedPairSource(source.seed, next_width, frame)
        if any(successor.bit_length(index) > max_state_bits for index in range(8)):
            return None
    result = PaddedEntrySource(source.seed, source.width, source.frame, successor)
    if any(result.bit_length(index) > max_state_bits for index in (0, 1)):
        return None
    return result


def issue_padded_pair(
    seed: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    *,
    scratch: int | None = None,
) -> PaddedPairSource | None:
    if seed <= 0:
        return None
    width = (seed.bit_length() + 2) // 3
    padding = ((seed & -seed).bit_length() - 1) // 3
    occupied = width - padding
    if width < 2 * occupied + 8:
        return None
    digits = bytearray(iter_digits_lsd(seed >> (3 * padding), 8))
    digits.reverse()
    frame = tuple(digits)
    ledger.bump(_SOURCE_DIGITS, len(frame))
    source = PaddedPairSource(seed, width, frame)
    if frame[0] & 2 or (frame[0] == 5 and len(frame) > 1 and frame[1] & 2):
        if scratch is None:
            return None
        with ledger.reservation(scratch, nodes=2 * occupied + 8):
            return _issue_padded_entry(source, padding, max_state_bits, ledger)
    if any(source.bit_length(index) > max_state_bits for index in range(8)):
        return None
    return source
