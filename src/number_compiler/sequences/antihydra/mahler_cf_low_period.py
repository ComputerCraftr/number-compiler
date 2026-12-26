"""Finite low-column responses of the physical decimal powers of five.

The operator is source independent. Its caller authenticates the physical
row, exponent and significant width before applying the suffix response.
"""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    MatrixEntries,
    append_decimal_value,
    decimal_action_inverse,
    multiply_entries,
)

# Each phase adds its most significant digit to an already shared suffix.
# For four columns, the settled cycle in exponent order starts at 0625.
_FINAL_5 = Matrix2.digit(6)
_FINAL_2 = Matrix2.digit(3)
SETTLED_TENS_ACTION = _FINAL_2.entries
_FINAL_25 = _FINAL_2.multiply(_FINAL_5)
_FINAL_125 = Matrix2.digit(2).multiply(_FINAL_25)


def _half_turn(matrix: MatrixEntries) -> MatrixEntries:
    a, b, c, d = matrix
    return a + 5 * c, b + 5 * d, c, d


_FINAL_625 = Matrix2(_half_turn(_FINAL_125.entries))
_FINAL_0625 = Matrix2.digit(1).multiply(_FINAL_625).entries
_FINAL_3125 = Matrix2.digit(4).multiply(_FINAL_125).entries
_SETTLED_ACTIONS = (
    (_FINAL_5.entries,),
    (_FINAL_25.entries,),
    (_FINAL_125.entries, _FINAL_625.entries),
    (
        _FINAL_0625,
        _FINAL_3125,
        _half_turn(_FINAL_0625),
        _half_turn(_FINAL_3125),
    ),
)


def settled_low_action(exponent: int, columns: int) -> MatrixEntries:
    """Select the immutable ordered action at a settled one-to-six digit cut."""
    if type(columns) is not int or type(exponent) is not int:
        raise TypeError("settled suffix needs integral width and exponent")
    if not 1 <= columns <= 6 or exponent < columns:
        raise ValueError("unsettled low-column phase")
    actions: tuple[MatrixEntries, ...]
    if columns <= len(_SETTLED_ACTIONS):
        actions = _SETTLED_ACTIONS[columns - 1]
    else:
        from .mahler_cf_low_phase56 import ACTIONS

        actions = ACTIONS[columns - 5]
    return actions[(exponent - columns) % len(actions)]


def settled_interval(exponent: int, length: int, trailing: int) -> MatrixEntries:
    """Remove the right boundary of a settled action in physical order."""
    if length == trailing == 1:
        return SETTLED_TENS_ACTION
    action = settled_low_action(exponent, length + trailing)
    if trailing:
        tail = settled_low_action(exponent, trailing)
        return multiply_entries(action, decimal_action_inverse(tail, trailing))
    return action


def low_suffix_response(
    exponent: int, columns: int, *, reserve_bits: Callable[[int], None]
) -> Matrix2:
    """Return the MSD-first CF action of a settled physical low suffix.

    For exponent n >= columns c, 5**n is divisible by 5**c. Its low
    decimal suffix is 5**c times 5**(n-c) reduced modulo 2**c.
    The latter has period 1 for c <= 2, otherwise 2**(c-2). The caller
    must bind this source-free response to its live physical row.
    """
    if type(exponent) is not int or type(columns) is not int:
        raise TypeError("low-column exponent and width must be integers")
    if not 1 <= columns <= 16 or exponent < columns:
        raise ValueError("low-column response needs a settled 1..16 digit suffix")
    if not callable(reserve_bits):
        raise TypeError("low-column response requires a scratch owner")
    if columns > 6:
        return low_interval_response(exponent, columns, 0, reserve_bits=reserve_bits)
    reserve_bits(32 * (columns + exponent.bit_length() + 128))
    return Matrix2(settled_low_action(exponent, columns))


def low_interval_response(
    exponent: int, length: int, trailing: int, *, reserve_bits: Callable[[int], None]
) -> Matrix2:
    """Read a settled physical interval, including its leading zero digits."""
    if any(type(value) is not int for value in (exponent, length, trailing)):
        raise TypeError("low-column interval parameters must be integers")
    depth = length + trailing
    if length < 1 or trailing < 0 or depth > 16 or exponent < depth:
        raise ValueError("low-column interval needs a settled 1..16 digit cut")
    if not callable(reserve_bits):
        raise TypeError("low-column response requires a scratch owner")
    reserve_bits(32 * (depth + exponent.bit_length() + 128))
    from number_compiler.arithmetic.fields.dyadic_unit_phase import (
        known_exponent_unit_suffix,
    )

    residue = known_exponent_unit_suffix(5, exponent - depth, depth, max_bits=depth)
    value = (5**length * residue) >> trailing
    return Matrix2(append_decimal_value(value, 10 ** (length - 1), (1, 0, 0, 1)))
