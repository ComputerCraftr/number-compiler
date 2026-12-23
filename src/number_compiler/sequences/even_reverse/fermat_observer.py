"""Unproved constant-size coordinates for a proposed radix family entry."""

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted


def entry_digits(m: int, tick: int, *, max_digit_bits: int) -> tuple[int, ...]:
    """Return proposed seed-one entry digits in most-significant-first order.

    These coordinates are an observer until their orbit binding is proved.
    """
    require_integer(m, "m", 2)
    require_integer(tick, "tick", 0)
    require_integer(max_digit_bits, "max digit bits", 1)
    if not 2 * m <= tick <= 4 * m + 1:
        raise ValueError("tick is outside the proposed entry interval")
    if tick in (2 * m, 4 * m, 4 * m + 1):
        required = 2 * m if tick == 4 * m else 2 * m - 1
        if required > max_digit_bits:
            raise BudgetExhausted("digit bit budget exceeded")
        # Construct q using at most its own bit width.
        q = 2 * (((1 << (2 * m - 1)) - 1) // 3) + 1
        if tick == 2 * m:
            return (1, q + 1)
        if tick == 4 * m:
            return (1, q + 2, q + 1, 1 << (2 * m - 1))
        return (1, q + 2, 3, 4, 2)
    offset = tick - 2 * m
    j = offset // 2
    required = 2 * j + 2 if offset % 2 else 2 * j + 1
    if required > max_digit_bits:
        raise BudgetExhausted("digit bit budget exceeded")
    four = 1 << (2 * j)
    if offset % 2:
        return (four, 2 * four, 2 * four)
    return (four, four, four // 2)
