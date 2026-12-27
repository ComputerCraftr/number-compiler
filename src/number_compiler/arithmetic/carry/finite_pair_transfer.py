"""Finite ordered carry rails for an already authenticated pair aperture.

The caller owns source identity, birth schedule, bounds and resource charging.
Masks overapproximate each cell independently; no orbit is issued here.
"""

from number_compiler.arithmetic.carry.carry_monoid import apply_carry_fn, value_carry_fn
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded


class UnresolvedPairWindow(ValueError):
    """The finite aperture does not isolate the requested ordered ports."""


def _members(mask: int, size: int) -> tuple[int, ...]:
    return tuple(index for index in range(size) if mask & (1 << index))


def _singleton(mask: int) -> bool:
    return mask != 0 and mask & (mask - 1) == 0


def _carry_set(symbols: int, inlets: int, radix: int) -> int:
    result = 0
    for symbol in _members(symbols, 2 * radix - 1):
        action = value_carry_fn(symbol, radix)
        for inlet in _members(inlets, 2):
            result |= 1 << apply_carry_fn(action, inlet)
    return result


def _digit_set(symbols: int, inlets: int, radix: int) -> int:
    result = 0
    for symbol in _members(symbols, 2 * radix - 1):
        for inlet in _members(inlets, 2):
            result |= 1 << ((symbol + inlet) % radix)
    return result


def _sum_set(low: int, high: int, radix: int) -> int:
    result = 0
    for a in _members(low, radix):
        for b in _members(high, radix):
            result |= 1 << (a + b)
    return result


def finite_pair_digit(
    cells: list[int], radix: int, position: int, *, max_work: int
) -> int:
    """Resolve a digit only if all exterior carry choices agree."""
    if type(radix) is not int or not 2 <= radix <= 256:
        raise ValueError("invalid finite pair radix")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("invalid finite pair work cap")
    if type(cells) is not list:
        raise ValueError("invalid finite pair masks")
    if 8 * len(cells) * (2 * radix - 1) ** 2 > max_work:
        raise BlockContextBudgetExceeded("finite pair digit exceeds work budget")
    if any(
        type(x) is not int or x <= 0 or x.bit_length() > 2 * radix - 1 for x in cells
    ):
        raise ValueError("invalid finite pair masks")
    if type(position) is not int or not 0 <= position < len(cells):
        raise ValueError("invalid finite pair digit position")
    carry = 3
    for symbols in cells[:position]:
        carry = _carry_set(symbols, carry, radix)
    digit = _digit_set(cells[position], carry, radix)
    if not _singleton(digit):
        raise UnresolvedPairWindow("digit carry remains non-singleton")
    return digit.bit_length() - 1


def ordered_pair_digits(
    previous: int, current: int, birth: int, low_inlet: int, high_inlet: int, radix: int
) -> tuple[int, int]:
    """Render the existing ordered pair recurrence for checked scalar inlets."""
    if type(radix) is not int or radix < 2:
        raise ValueError("invalid finite pair radix")
    if any(
        type(x) is not int for x in (previous, current, birth, low_inlet, high_inlet)
    ):
        raise TypeError("finite pair values must be exact integers")
    if not (0 <= previous <= 2 * radix - 2 and 0 <= current <= 2 * radix - 2):
        raise ValueError("finite pair symbol lies outside its radix")
    if birth not in (0, 1) or low_inlet not in (0, 1) or high_inlet not in (0, 1):
        raise ValueError("invalid finite pair inlet or birth")
    return (current + low_inlet) % radix, (
        (previous if birth else current) + high_inlet
    ) % radix


def finite_pair_layer(
    cells: list[int],
    radix: int,
    birth: int,
    begin: int,
    end: int,
    *,
    ordered: bool,
    max_work: int,
) -> tuple[list[int], tuple[tuple[int, int], ...]]:
    """Transfer one charged aperture with arbitrary exterior carry inlets."""
    if type(radix) is not int or not 2 <= radix <= 256:
        raise ValueError("invalid finite pair radix")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("invalid finite pair work cap")
    if type(cells) is not list:
        raise ValueError("invalid finite pair masks")
    if 8 * len(cells) * (2 * radix - 1) ** 2 > max_work:
        raise BlockContextBudgetExceeded("finite pair transfer exceeds work budget")
    if any(
        type(x) is not int or x <= 0 or x.bit_length() > 2 * radix - 1 for x in cells
    ):
        raise ValueError("invalid finite pair masks")
    if type(birth) is not int or birth not in (0, 1) or type(ordered) is not bool:
        raise ValueError("invalid finite pair birth or output mode")
    n = len(cells)
    if type(begin) is not int or type(end) is not int or not 1 <= begin < end <= n - 1:
        raise ValueError("invalid finite pair demand")
    left, right = [0] * n, [0] * n
    carry = 3
    for i, symbols in enumerate(cells):
        left[i] = carry
        carry = _carry_set(symbols, carry, radix)
    carry = 3
    for i in range(n - 1, -1, -1):
        right[i] = carry
        carry = _carry_set(cells[i], carry, radix)
    if not _singleton(left[begin]) or not _singleton(right[end - 1]):
        raise UnresolvedPairWindow("ordered cut carry remains non-singleton")
    output: list[int] = []
    selected: list[tuple[int, int]] = []
    for i in range(1, n - 1):
        low = _digit_set(cells[i], left[i], radix)
        if birth:
            high = _digit_set(
                cells[i - 1], _carry_set(cells[i], right[i], radix), radix
            )
            if begin <= i < end and not _singleton(high):
                raise UnresolvedPairWindow(
                    "birth high predecessor remains non-singleton"
                )
        else:
            high = _digit_set(cells[i], right[i], radix)
        if ordered and begin <= i < end:
            if not _singleton(low) or not _singleton(high):
                raise UnresolvedPairWindow("ordered output remains non-singleton")
            selected.append((low.bit_length() - 1, high.bit_length() - 1))
        output.append(_sum_set(low, high, radix))
    return output, tuple(selected)
