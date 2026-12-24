"""Bounded product and integral power for exact radix-marked sources."""

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted


def scale_product(left: int, right: int, limit: int, *, label: str = "2rev10") -> int:
    require_integer(left, "scale multiplicand", 0)
    require_integer(right, "scale factor", 0)
    require_integer(limit, f"maximum {label} state bits", 1)
    if not left or not right:
        return 0
    bits = left.bit_length() + right.bit_length()
    if bits - 1 > limit or (bits > limit and left > ((1 << limit) - 1) // right):
        raise BudgetExhausted(f"{label} scaled value exceeds --max-state-bits")
    return left * right


def radix_scale(radix: int, power: int, max_bits: int, *, label: str = "radix") -> int:
    require_integer(radix, "radix", 2)
    require_integer(power, "radix places", 0)
    require_integer(max_bits, "maximum state bits", 1)
    if power * (radix.bit_length() - 1) >= max_bits:
        raise BudgetExhausted("radix scale exceeds --max-state-bits")
    scale, factor = 1, radix
    while power:
        if power & 1:
            scale = scale_product(scale, factor, max_bits, label=label)
        power >>= 1
        if power:
            factor = scale_product(factor, factor, max_bits, label=label)
    return scale
