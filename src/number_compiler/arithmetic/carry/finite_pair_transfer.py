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


def nonpropagating_growth_digits(
    previous: int, current: int, radix: int, *, low_inlet: int, high_inlet: int
) -> tuple[int, int]:
    """Transfer ordered growth rails only at two authenticated carry resets.

    For f(s)=s-(radix-1)[s>=radix], the two digits are
    f(current)+c_previous-c_current and f(previous)+c_current-c_previous.
    The signed corrections cancel only after the ordered digits are added.
    Source identity, birth and acquisition work belong to the caller.
    """
    if type(radix) is not int or not 2 <= radix <= 256:
        raise ValueError("invalid finite pair radix")
    if any(type(x) is not int for x in (previous, current, low_inlet, high_inlet)):
        raise TypeError("finite pair values must be exact integers")
    if not (0 <= previous <= 2 * radix - 2 and 0 <= current <= 2 * radix - 2):
        raise ValueError("finite pair symbol lies outside its radix")
    previous_action = value_carry_fn(previous, radix)
    current_action = value_carry_fn(current, radix)
    previous_carry = apply_carry_fn(previous_action, 0)
    current_carry = apply_carry_fn(current_action, 0)
    if (
        previous_carry != apply_carry_fn(previous_action, 1)
        or current_carry != apply_carry_fn(current_action, 1)
        or low_inlet != previous_carry
        or high_inlet != current_carry
    ):
        raise UnresolvedPairWindow(
            "growth pair requires both authenticated reset carries"
        )
    previous_normalized = previous - (radix - 1) * previous_carry
    current_normalized = current - (radix - 1) * current_carry
    return (
        current_normalized + previous_carry - current_carry,
        previous_normalized + current_carry - previous_carry,
    )


def maximal_propagate_snap(
    radix: int,
    width: int,
    start: int,
    stop: int,
    low_flank: int,
    high_flank: int,
    birth: int,
) -> tuple[int, int, int, bool] | None:
    """Return the guarded overlap of an authenticated maximal propagate run.

    The caller owns the source run, both adjacent pair sums and the actual
    terminal birth. The boolean says maximality follows from this local
    information; a mixed-flank, no-birth run may weld to a neighbor.
    This constant-work action neither scans nor issues a source tape.
    """
    values = (radix, width, start, stop, low_flank, high_flank, birth)
    if any(type(value) is not int for value in values):
        raise TypeError("propagate-run ports must be exact integers")
    if radix < 2 or not (0 < start < stop < width // 2):
        raise ValueError("invalid interior propagate-run geometry")
    if not (0 <= low_flank <= 2 * (radix - 1)) or not (
        0 <= high_flank <= 2 * (radix - 1)
    ):
        raise ValueError("propagate-run flank outside pair-sum range")
    if low_flank == radix - 1 or high_flank == radix - 1:
        raise ValueError("propagate-run flank does not prove maximality")
    if birth not in (0, 1):
        raise ValueError("birth must be zero or one")
    first = start + birth
    if first >= stop:
        return None
    low_carry = int(low_flank >= radix)
    high_carry = int(high_flank >= radix)
    pair_sum = (radix - 1 + low_carry) % radix + (radix - 1 + high_carry) % radix
    return first, stop, pair_sum, bool(birth or low_carry == high_carry)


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


def finite_pair_sequence_work(
    span: int, steps: int, radix: int, *, work_per_cell: int | None = None
) -> int:
    """Bound the complete shrinking aperture before any source acquisition."""
    if any(type(value) is not int for value in (span, steps, radix)):
        raise TypeError("finite pair geometry requires exact integers")
    if not 2 <= radix <= 256 or steps < 1 or span < 2 * steps + 1:
        raise ValueError("invalid finite pair sequence geometry")
    minimum = 8 * (2 * radix - 1) ** 2
    if work_per_cell is None:
        work_per_cell = minimum
    if type(work_per_cell) is not int or work_per_cell < minimum:
        raise ValueError("finite pair per-cell budget is insufficient")
    return work_per_cell * steps * (span - steps + 1)


def finite_pair_sequence(
    cells: list[int],
    radix: int,
    births: tuple[int, ...],
    begin: int,
    end: int,
    *,
    ordered: bool,
    require_singleton: bool,
    max_work: int,
    work_per_cell: int | None = None,
) -> tuple[list[int], tuple[tuple[int, int], ...]]:
    """Transfer all phases with exact chronological cut coordinates."""
    if type(cells) is not list or type(births) is not tuple:
        raise TypeError("finite pair sequence requires a list and birth tuple")
    if type(begin) is not int or type(end) is not int:
        raise TypeError("finite pair cut requires exact integers")
    if type(ordered) is not bool or type(require_singleton) is not bool:
        raise TypeError("finite pair output flags must be boolean")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("invalid finite pair work cap")
    steps = len(births)
    work = finite_pair_sequence_work(
        len(cells), steps, radix, work_per_cell=work_per_cell
    )
    if work > max_work:
        raise BlockContextBudgetExceeded("finite pair sequence exceeds work budget")
    if any(type(birth) is not int or birth not in (0, 1) for birth in births):
        raise ValueError("finite pair birth must be zero or one")
    if not steps <= begin < end <= len(cells) - steps:
        raise ValueError("invalid finite pair sequence demand")
    per_cell = work_per_cell if work_per_cell is not None else 8 * (2 * radix - 1) ** 2
    result = cells
    selected: tuple[tuple[int, int], ...] = ()
    for index, birth in enumerate(births):
        result, selected = finite_pair_layer(
            result,
            radix,
            birth,
            begin - index,
            end - index,
            ordered=ordered and index == steps - 1,
            max_work=per_cell * len(result),
        )
    if require_singleton:
        demanded = result[begin - steps : end - steps]
        if len(demanded) != end - begin or any(
            not _singleton(mask) for mask in demanded
        ):
            raise UnresolvedPairWindow("demanded pair output remains non-singleton")
    if ordered and len(selected) != end - begin:
        raise ValueError("finite pair ordered output extent changed")
    return result, selected
