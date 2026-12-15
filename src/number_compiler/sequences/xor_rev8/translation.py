"""Source-issued translating words for XOR with three times octal reversal."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.resources.ledger import ResourceLedger

_TRANSLATION_BAND_DIGITS = "xor_rev8_translation_band_digits"
_TRANSLATION_MOTIF_DIGIT_READS = "xor_rev8_translation_motif_digit_reads"
_TRANSLATION_VALUE_BUILDS = "xor_rev8_translation_value_builds"
_TRANSLATION_SOURCE_DIGITS = "xor_rev8_translation_source_digits"


def motif_digit(packed: bytes, position: int) -> int:
    bit = 3 * position
    byte, shift = divmod(bit, 8)
    value = packed[byte] >> shift
    if shift > 5 and byte + 1 < len(packed):
        value |= packed[byte + 1] << (8 - shift)
    return value & 7


@dataclass(frozen=True, slots=True)
class TranslationSource:
    """A padded octal motif, bound to the original integer source.

    The motif has only digits 0, 1, and 2, with no common bits in
    adjacent digits. Its low and high ends are nonzero. The padding is
    at least its width, so its reversed image occupies a disjoint block.
    """

    seed: int
    motif: bytes
    motif_bits: int
    width: int
    padding: int
    entry: int

    def binding(self) -> tuple[object, ...]:
        return (
            self.seed,
            self.motif,
            self.motif_bits,
            self.width,
            self.padding,
            self.entry,
        )

    @property
    def retained_nodes(self) -> int:
        """Account for the packed motif and its constant-size metadata."""
        return 6 + (len(self.motif) + 7) // 8

    def bit_length(self, index: int) -> int:
        """Return the exact physical bit length without constructing the value."""
        if type(index) is not int or index < 0:
            raise ValueError("translation index must be a nonnegative integer")
        if index < self.entry:
            return (1, 2, 3)[index]
        pairs = (index - self.entry) // 2
        return self.motif_bits + 3 * (self.padding + pairs)

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        """Read octal digits in units-first order from the issued source."""
        if type(index) is not int or index < 0:
            raise ValueError("translation index must be a nonnegative integer")
        if type(start) is not int or start < 0:
            raise ValueError("octal band start must be a nonnegative integer")
        if type(count) is not int or count < 1:
            raise ValueError("octal band width must be a positive integer")
        if type(ledger) is not ResourceLedger:
            raise TypeError("translation band needs its source work ledger")
        if index < self.entry:
            value = (1, 2, 4)[index]
            ledger.bump(_TRANSLATION_BAND_DIGITS, count)
            return (value if start == 0 else 0,) + (0,) * (count - 1)

        pairs, odd = divmod(index - self.entry, 2)
        high_start = self.padding + pairs
        result: list[int] = []
        motif_reads = 0
        for position in range(start, start + count):
            high_position = position - high_start
            if 0 <= high_position < self.width:
                digit = motif_digit(self.motif, high_position)
                motif_reads += 1
            elif odd and position < self.width:
                # The reflected multiplier is carry-free because every
                # source digit is at most two.
                digit = 3 * motif_digit(self.motif, self.width - 1 - position)
                motif_reads += 1
            else:
                digit = 0
            result.append(digit)
        ledger.bump(_TRANSLATION_BAND_DIGITS, count)
        ledger.bump(_TRANSLATION_MOTIF_DIGIT_READS, motif_reads)
        return tuple(result)

    def value(self, index: int, ledger: ResourceLedger) -> int:
        """Build an endpoint after the owner has checked its exact bit length."""
        if type(index) is not int or index < 0:
            raise ValueError("translation index must be a nonnegative integer")
        if type(ledger) is not ResourceLedger:
            raise TypeError("translation value needs its source work ledger")
        if index < self.entry:
            return (1, 2, 4)[index]
        pairs, odd = divmod(index - self.entry, 2)
        result = int.from_bytes(self.motif, "little") << (3 * (self.padding + pairs))
        if odd:
            # Fold small base-8 cells in bounded chunks to avoid a quadratic
            # per-digit integer shift for a long admitted source.
            correction = bytearray((3 * self.width + 7) // 8)
            for position in range(self.width):
                digit = 3 * motif_digit(self.motif, self.width - 1 - position)
                bit = 3 * position
                byte, shift = divmod(bit, 8)
                correction[byte] |= (digit << shift) & 255
                if shift > 5 and byte + 1 < len(correction):
                    correction[byte + 1] |= digit >> (8 - shift)
            result ^= int.from_bytes(correction, "little")
            ledger.bump(_TRANSLATION_MOTIF_DIGIT_READS, self.width)
        ledger.bump(_TRANSLATION_VALUE_BUILDS)
        return result


def issue_translation(seed: int, ledger: ResourceLedger) -> TranslationSource | None:
    """Admit a seed-1 entry or an exact nonoverlapping translating word."""
    if type(seed) is not int or seed < 0:
        raise ValueError("translation seed must be a nonnegative integer")
    if type(ledger) is not ResourceLedger:
        raise TypeError("translation source needs its work ledger")
    if seed == 1:
        ledger.bump(_TRANSLATION_SOURCE_DIGITS, 1)
        return TranslationSource(seed, b"\x01", 1, 1, 1, 3)
    if not seed:
        return None

    lowest_bit = (seed & -seed).bit_length() - 1
    padding = lowest_bit // 3
    if not padding:
        return None
    motif = seed >> (3 * padding)
    width = (motif.bit_length() + 2) // 3
    if padding < width:
        return None
    motif_bits = motif.bit_length()
    packed = motif.to_bytes((motif_bits + 7) // 8, "little")
    previous = 0
    for position in range(width):
        digit = motif_digit(packed, position)
        if digit > 2 or digit & previous:
            ledger.bump(_TRANSLATION_SOURCE_DIGITS, position + 1)
            return None
        previous = digit
    ledger.bump(_TRANSLATION_SOURCE_DIGITS, width)
    return TranslationSource(seed, packed, motif_bits, width, padding, 0)
