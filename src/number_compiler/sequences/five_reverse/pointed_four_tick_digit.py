"""Bounded four-tick physical digit receiver for decimal five-reversal."""

from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger

_RESPONSE_IDS = bytes.fromhex(
    "0000010a0b0b0a0100000b0b0a010000010a0b0b0202030c0d0d0c0302020d0d"
    "0c030202030c0d0d0404050e0f0f0e0504040f0f0e050404050e0f0f06060710"
    "1111100706061111100706060710111108080912131312090808131312090808"
    "09121313"
)
# The bank has 20 source responses. The identity is the 21st fibre action
# and is never issued by a source gate. Each row indexes the final digit // 2.
_RESPONSES = bytes.fromhex(
    "000000000000050005000101010101010601060102020202020207020702030303"
    "030303080308030404040404040904090405000500050505050505060106010606"
    "06060606070207020707070707070803080308080808080809040904090909090909"
)


def five_receiving_alignment(source: int) -> int | None:
    """Return the units-first displacement for an admitted positive image."""
    border = source % 1000
    if border % 5 or border % 50 == 0:
        return None
    hundreds, tail = divmod(border, 100)
    tens, units = divmod(tail, 10)
    if units == 5:
        return 1 - (tens // 2) % 2
    parity = (hundreds // 2) % 2
    if tens == 1:
        return -parity
    if tens == 4:
        return parity - 1
    return int(tens in (2, 3, 6, 7))


def _gate(seam: int, digit: int) -> tuple[int, int]:
    signal = 5 * (seam % 2) + digit // 2
    carry, parity = divmod(signal, 2)
    return digit % 2 + 2 * carry, 5 * parity + seam // 2


def five_four_tick_digit(cells: tuple[int, ...]) -> int:
    """Use exact inlet states on four cells and only the fifth cell's digit."""
    if len(cells) != 5:
        raise ValueError("the receiving action needs five source digits")
    lower = upper = 0
    for digit in cells[:4]:
        lower, emitted = _gate(lower, digit)
        upper, _ = _gate(upper, emitted)
    response = _RESPONSE_IDS[lower + 10 * upper]
    return _RESPONSES[5 * response + cells[4] // 2]


def pointed_four_tick_digit(
    source: int, position: int, ledger: ResourceLedger, owner: int
) -> int | None:
    """Read the strict interior of the exact source without a physical row."""
    bits = source.bit_length()
    width_bound = (bits * 30103 + 99999) // 100000
    if position < 1 or position > width_bound:
        return None
    # A power, quotient and remainder may coexist with the bounded cell tuple.
    scratch = 16 + (4 * bits + 63) // 64
    with ledger.reservation(owner, entries=16, nodes=scratch):
        displacement = five_receiving_alignment(source)
        if displacement is None:
            return None
        center = position - displacement
        if center < 2 or center + 2 >= width_bound:
            return None
        window = source // 10 ** (center - 2)
        if window < 10000:
            return None
        return five_four_tick_digit(digits_lsd(window % 100000, 10, 5))
