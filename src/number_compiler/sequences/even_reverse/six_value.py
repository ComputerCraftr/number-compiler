"""Bounded affine evaluation of the seed-one base-six phase words."""

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse.core import bounded_product
from number_compiler.sequences.even_reverse.six_observer import SIX_PHASE_ROWS


def _append(value: int, digits: str, max_bits: int) -> int:
    for digit in digits:
        value = bounded_product(value, 6, int(digit), max_bits)
    return value


def repeat_block(value: int, block: str, count: int, max_bits: int) -> int:
    """Apply x -> 6^len(block) * x + block by binary composition."""
    return _repeat_block(value, block, count, max_bits, [])


def _repeat_block(
    value: int, block: str, count: int, max_bits: int, gains: list[int]
) -> int:
    """Share only checked radix powers within one equal-width phase query."""
    if not count:
        return value
    if not gains:
        gains.append(_append(1, "0" * len(block), max_bits))
    level = 0
    factor = gains[level]
    part = _append(0, block, max_bits)
    while count:
        if count & 1:
            value = bounded_product(value, factor, part, max_bits)
        count //= 2
        if count:
            part = bounded_product(part, factor, part, max_bits)
            level += 1
            if level == len(gains):
                gains.append(bounded_product(factor, factor, 0, max_bits))
            factor = gains[level]
    return value


def seed_one_value(index: int, max_bits: int) -> int:
    """Evaluate the source-linked phase word, refusing before large allocation."""
    if 2 * (index - 1) >= max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    cycle, phase = divmod(index - 12, 12)
    left, middle, right, suffix = SIX_PHASE_ROWS[phase]
    # The right action has the same gains and cap. Only its offsets differ.
    # Compute gains lazily on the left so first refusal stays in source order.
    if len(left) != len(right):
        raise ValueError("inconsistent phase block widths")
    gains: list[int] = []
    value = _repeat_block(1, left, cycle, max_bits, gains)
    value = _append(value, middle, max_bits)
    value = _repeat_block(value, right, cycle, max_bits, gains)
    return _append(value, suffix, max_bits)
