"""Source-bound fixed-width paired transfer for doubled XOR reversal."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.resources.ledger import ResourceLedger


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

    def _emitted(self, position: int, phase: int) -> int:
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

    def _digit(self, index: int, position: int) -> int:
        pairs, odd = divmod(index, 2)
        phase = 0 if not pairs else 1 + (pairs - 1) % 3
        if position < 0 or position >= self.width:
            return 0
        high = self._emitted(self.width - 1 - position, phase)
        if not odd:
            return high
        low = (
            2 * self._emitted(position, phase)
            + (self._emitted(position - 1, phase) >= 4)
        ) % 8
        return high ^ low

    def bit_length(self, index: int) -> int:
        return 3 * (self.width - 1) + self._digit(index, self.width - 1).bit_length()

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        result = tuple(
            self._digit(index, position) for position in range(start, start + count)
        )
        ledger.bump("xor_rev8_padded_pair_band_digits", count)
        return result


def issue_padded_pair(
    seed: int, max_state_bits: int, ledger: ResourceLedger
) -> PaddedPairSource | None:
    if seed <= 0:
        return None
    width = (seed.bit_length() + 2) // 3
    padding = ((seed & -seed).bit_length() - 1) // 3
    occupied = width - padding
    if width < 2 * occupied + 8:
        return None
    digits = format(seed >> (3 * padding), "o")
    ledger.bump("xor_rev8_padded_pair_source_digits", len(digits))
    frame = tuple(int(digit) for digit in digits)
    if frame[0] & 2 or (frame[0] == 5 and len(frame) > 1 and frame[1] & 2):
        return None
    source = PaddedPairSource(seed, width, frame)
    if any(source.bit_length(index) > max_state_bits for index in range(8)):
        return None
    return source
