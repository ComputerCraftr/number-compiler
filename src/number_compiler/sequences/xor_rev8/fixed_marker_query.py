"""Compose independently checked fixed-marker views at their ordered seam."""

from fractions import Fraction

from number_compiler.arithmetic.carry.octal_word import octal_scalar_step
from number_compiler.arithmetic.fields.certified_real import CertifiedReal
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8.fixed_marker_source import CheckedMarkerView


def checked_integer_prefix(
    first: CheckedMarkerView | None,
    high: CheckedMarkerView | None,
    *,
    source: Fraction | RootSeed | CertifiedReal,
    max_state_bits: int,
    width: int,
    limit: int,
    multiplier: int,
    work: int,
    first_digits: tuple[int, ...],
    high_digits: tuple[int, ...],
) -> tuple[int, ...] | None:
    """Reuse a covered checked first prefix; decline when more source is needed.

    For the covered case the omitted zero-start read has exactly the first
    read's charge plus seven units for each additional digit: one issue unit,
    two witness units and four independent-check units. Extending the checked
    product within the same source precision adds three units per digit for
    generation, witness storage and independent checking. An insufficient budget
    declines so the original read remains the first-refusal authority.
    """
    if first is None or high is None:
        return None
    if (
        type(first.source) is not type(source)
        or first.source != source
        or type(high.source) is not type(source)
        or high.source != source
        or first.max_state_bits != max_state_bits
        or high.max_state_bits != max_state_bits
        or first.multiplier != multiplier
        or high.multiplier != multiplier
        or first.start != 0
        or first.count != 1
        or high.start != width
        or first.witness.output != first_digits
        or high.witness.output != high_digits
        or high.count != len(high_digits)
        or type(width) is not int
        or type(limit) is not int
        or type(work) is not int
        or type(first.work) is not int
        or first.work < 1
        or type(multiplier) is not int
        or multiplier not in (2, 3)
        or width < 0
        or not 0 < limit <= width + high.count
    ):
        raise ValueError("checked fixed-marker view binding changed")
    left, right = first.witness, high.witness
    if len(left.whole_lsd) != width or left.whole_lsd != right.whole_lsd:
        raise ValueError("checked fixed-marker source seam changed")
    for a, b in (
        (left.fraction_msd, right.fraction_msd),
        (left.first_product_lsd, right.first_product_lsd),
    ):
        common = min(len(a), len(b))
        if a[:common] != b[:common]:
            raise ValueError("checked fixed-marker source seam changed")
    product = left.first_product_lsd
    extra = max(0, limit - len(product))
    if extra:
        product = right.first_product_lsd
    if (
        limit > len(product)
        or max(0, limit - width) > len(left.fraction_msd)
        or first.work + 7 * (limit - 1) + 3 * extra > work
        or limit > work
    ):
        return None

    def digit(exponent: int) -> int:
        if exponent < 0:
            return left.fraction_msd[-exponent - 1]
        source = left.whole_lsd[exponent] if exponent < width else 0
        return source ^ product[exponent]

    carry = left.incoming
    output: list[int] = []
    for position in range(limit):
        if position == width and carry != right.incoming:
            raise ValueError("checked fixed-marker carry seam changed")
        carry, item = octal_scalar_step(
            digit(position), digit(width - 1 - position), multiplier, carry
        )
        if position == 0 and item != first_digits[0]:
            raise ValueError("checked fixed-marker initial output changed")
        if position >= width and item != high_digits[position - width]:
            raise ValueError("checked fixed-marker output seam changed")
        output.append(item)
    if limit == width and carry != right.incoming:
        raise ValueError("checked fixed-marker carry seam changed")
    return tuple(output)
