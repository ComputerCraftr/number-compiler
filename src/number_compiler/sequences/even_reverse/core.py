"""Exact bounded ordinary reversal followed by multiplication in an even radix."""

import os
from collections.abc import Callable, Generator

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _family(radix: int, multiplier: int) -> None:
    require_integer(radix, "radix", 4)
    require_integer(multiplier, "multiplier", 2)
    if radix % 2 or radix % multiplier:
        raise ValueError("radix must be even and divisible by the multiplier")


def bounded_product(left: int, right: int, addend: int, max_bits: int) -> int:
    """Check a lower bit bound before allocating the exact product."""
    if left and right and left.bit_length() + right.bit_length() - 1 > max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    result = left * right + addend
    if result.bit_length() > max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    return result


def _observed_source_digits(
    value: int, radix: int, observe: Callable[[int], None]
) -> Generator[int, None, None]:
    source = iter_digits_lsd(value, radix)
    try:
        for digit in source:
            observe(digit)
            yield digit
    finally:
        source.close()


def bounded_step(
    value: int,
    radix: int,
    multiplier: int,
    max_bits: int,
    *,
    _observe_digit: Callable[[int], None] | None = None,
) -> int:
    """Refuse before allocating a product that is certainly over budget."""
    reverse = 0
    digits = (
        iter_digits_lsd(value, radix)
        if _observe_digit is None
        else _observed_source_digits(value, radix, _observe_digit)
    )
    try:
        for digit in digits:
            reverse = bounded_product(reverse, radix, digit, max_bits)
        return bounded_product(multiplier, reverse, 0, max_bits)
    finally:
        digits.close()
        reverse = 0


def step(value: int, radix: int, multiplier: int, *, max_bits: int) -> int:
    """Apply one physical step with an exact output bit budget."""
    require_integer(value, "value", 0)
    require_integer(max_bits, "max bits", 1)
    _family(radix, multiplier)
    if value.bit_length() > max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    return bounded_step(value, radix, multiplier, max_bits)


_FINITE_H_MIN_STEPS = 31


def automatic_wide_requested(
    seed: int,
    index: int,
    radix: int,
    multiplier: int,
    max_bits: int,
    max_scratch_nodes: int | None,
) -> bool:
    """Restrict automatic dispatch to the qualified physical work range."""
    if not (
        multiplier == 2
        and radix in (6, 14)
        and 1024 <= index <= 1280
        and max_scratch_nodes is not None
        and radix**95 <= seed < radix**128
        and seed % radix
        and max_bits // radix.bit_length() - seed.bit_length() >= 512
        and "NUMBER_COMPILER_EXPERIMENTAL_EVEN_H_WIDE" not in os.environ
        and "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE" not in os.environ
    ):
        return False
    import platform
    import sys

    return sys.platform == "darwin" and platform.machine().lower() == "arm64"


def nth(
    seed: int,
    index: int,
    radix: int,
    multiplier: int,
    *,
    max_steps: int,
    max_bits: int,
    max_scratch_nodes: int | None = None,
) -> int:
    """Evaluate exactly under explicit physical-step and state-bit limits."""
    require_integer(seed, "seed", 0)
    require_integer(index, "index", 0)
    require_integer(max_steps, "max steps", 0)
    require_integer(max_bits, "max bits", 1)
    if max_scratch_nodes is not None:
        require_integer(max_scratch_nodes, "max scratch nodes", 0)
    _family(radix, multiplier)
    if index > max_steps:
        raise BudgetExhausted("step budget exceeded")
    if seed.bit_length() > max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    if seed == 1 and radix == 6 and multiplier == 3 and index >= 12:
        from number_compiler.sequences.even_reverse.six_value import seed_one_value

        return seed_one_value(index, max_bits)
    if (
        seed == 1
        and multiplier == 2
        and max_scratch_nodes is not None
        and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H") == "1"
    ):
        from number_compiler.sequences.even_reverse.dyadic_entry import try_dyadic_entry

        direct = try_dyadic_entry(radix, index, max_bits, max_scratch_nodes)
        if direct is not None:
            return direct
    value = seed
    consumed = 0
    requested = (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H")
        if index >= _FINITE_H_MIN_STEPS
        else "0"
    )
    automatic = requested is None and automatic_wide_requested(
        seed, index, radix, multiplier, max_bits, max_scratch_nodes
    )
    if automatic or requested == "1":
        from number_compiler.sequences.even_reverse.finite_h_runtime import (
            try_finite_prefix,
        )

        result = None
        if (
            max_scratch_nodes is not None
            and index >= 512
            and (
                automatic
                or os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H_WIDE") == "1"
            )
        ):
            from number_compiler.sequences.even_reverse.wide_h_scratch import (
                try_wide_prefix,
            )

            result = try_wide_prefix(
                seed, radix, multiplier, index, max_bits, max_scratch_nodes
            )
        if result is None and not automatic:
            result = try_finite_prefix(seed, radix, multiplier, index, max_bits)
        if result is not None:
            value, consumed = result
    for _ in range(index - consumed):
        value = bounded_step(value, radix, multiplier, max_bits)
    return value
