"""Source-authenticated fixed-width chart for doubled XOR reversal."""

from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.padded_pair import PaddedPairSource

_SOURCE_DIGITS = "xor_rev8_fixed_chart_source_digits"
_CHECKED_CELLS = "xor_rev8_fixed_chart_checked_cells"


def issue_fixed_chart(
    seed: int, max_state_bits: int, ledger: ResourceLedger
) -> PaddedPairSource | None:
    """Certify the fixed chart against every physical cell of its short orbit.

    The shared triad action computes its two-step entry and six-period tail.
    Each local transition, reflection boundary and width is checked against
    the input-bound chart before a far-future response can use it.
    """
    if type(seed) is not int or seed <= 0 or seed.bit_length() > max_state_bits:
        return None
    digits = bytearray(iter_digits_lsd(seed, 8))
    digits.reverse()
    frame = tuple(digits)
    width = len(frame)
    ledger.bump(_SOURCE_DIGITS, width)
    source = PaddedPairSource(seed, width, frame)
    for phase in range(8):
        if not source.digit_at(phase, width - 1) or source.digit_at(phase, 0) >= 4:
            return None
        if source.bit_length(phase) > max_state_bits:
            return None
        for position in range(width):
            current = source.digit_at(phase, position)
            if phase == 0 and current != frame[width - 1 - position]:
                return None
            reflected = source.digit_at(phase, width - 1 - position)
            inlet = source.digit_at(phase, width - position) >= 4
            expected = current ^ ((2 * reflected + inlet) % 8)
            ledger.bump(_CHECKED_CELLS)
            if source.digit_at(phase + 1, position) != expected:
                return None
    return source
