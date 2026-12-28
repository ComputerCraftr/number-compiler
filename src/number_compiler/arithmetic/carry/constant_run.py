"""Ordered carry transport through a constant reflected-digit run."""

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class ConstantRun:
    """Transient output followed by a fixed digit, with its exact carry and extent."""

    prefix: tuple[int, ...]
    digit: int
    repetitions: int
    carry: int
    extent: int
    evaluations: int


def radix_carry_cell(
    base: int, multiplier: int, digit: int, carry: int
) -> tuple[int, int]:
    """Return next carry and emitted digit of one exact radix source cell."""
    if (
        any(type(value) is not int for value in (base, multiplier, digit, carry))
        or base < 2
        or not 1 <= multiplier < base
        or not 0 <= digit < base
        or not 0 <= carry < multiplier
    ):
        raise ValueError("invalid radix carry cell")
    return divmod(multiplier * digit + carry, base)


def constant_run(
    base: int,
    multiplier: int,
    reflected_digit: int,
    inlet: int,
    length: int,
    *,
    xor_digit: int | None = None,
) -> ConstantRun:
    """Resolve the carry until fixed, then issue its complete repeated output.

    The caller owns the source alignment and physical normalization. With
    ``xor_digit`` the repeated output is the product digit XOR that source
    digit. Otherwise it is the product digit of reflected multiplication.
    """
    if (
        any(
            type(value) is not int
            for value in (base, multiplier, reflected_digit, inlet, length)
        )
        or base < 2
        or not 1 <= multiplier < base
        or not 0 <= reflected_digit < base
        or not 0 <= inlet < multiplier
        or length < 1
        or (
            xor_digit is not None
            and (
                type(xor_digit) is not int
                or not 0 <= xor_digit < base
                or base & (base - 1) != 0
            )
        )
    ):
        raise ValueError("invalid constant-run carry ports or alignment")
    carry = inlet
    prefix: list[int] = []
    extent = 0
    evaluations = 0
    remaining = length
    while remaining:
        following, digit = radix_carry_cell(base, multiplier, reflected_digit, carry)
        evaluations += 1
        emitted = digit if xor_digit is None else digit ^ xor_digit
        if following == carry:
            if emitted:
                extent = length
            return ConstantRun(
                tuple(prefix), emitted, remaining, carry, extent, evaluations
            )
        prefix.append(emitted)
        if emitted:
            extent = len(prefix)
        carry = following
        remaining -= 1
    return ConstantRun(tuple(prefix), 0, 0, carry, extent, evaluations)
