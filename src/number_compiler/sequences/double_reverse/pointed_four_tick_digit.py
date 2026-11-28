"""The source-independent, digit-only four-gate 2rev10 response bank.

The state index is an exact mixed-radix inlet assembled from four ordered
source digits.  Its class identifies only the function on the fifth digit;
it does not identify an outgoing port or authorize another physical step.
"""

from __future__ import annotations

_RESPONSE_IDS = bytes.fromhex(
    "000107000800080701080e0f130e140e14130f141b19021b001b0002190008090d080e"
    "080e0d090e14151a141b141b1a151b04050a040b040b0a050b111216111711171612"
    "171e1c061e041e04061c040b0c100b110b11100c1117181d171e171e1d181e"
)
# Each source gate has one output for inputs 0..4 and one for 5..9.
# Class 3 is the composition identity; a single source gate never selects it.
_HALF_RESPONSES = bytes.fromhex(
    "0000000200080000010101030109020002020204"
    "0301030303050402040404060503050505070604"
    "0606060807050707070908000806080809010907"
    "0909"
)


def _paired_gate(state: int, digit: int) -> tuple[int, int]:
    """Return the exact outgoing seam and its emitted digit."""
    signal = 2 * (state % 5) + digit // 5
    quotient, residue = divmod(signal, 5)
    return digit % 5 + 5 * quotient, 2 * residue + state // 5


def four_tick_source_digit(digits: tuple[int, int, int, int, int]) -> int:
    """Read one exact digit from a five-cell LSD-first source window."""
    if (
        type(digits) is not tuple
        or len(digits) != 5
        or any(type(digit) is not int or not 0 <= digit <= 9 for digit in digits)
    ):
        raise ValueError("four-tick digit action needs five exact decimal cells")
    lower = upper = 0
    for digit in digits[:4]:
        lower, emitted = _paired_gate(lower, digit)
        upper, _ = _paired_gate(upper, emitted)
    action = _RESPONSE_IDS[lower + 10 * upper]
    if action == 3:
        raise AssertionError("a source gate cannot be the identity action")
    return _HALF_RESPONSES[2 * action + digits[4] // 5]
