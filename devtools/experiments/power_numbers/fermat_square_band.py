"""Bounded projection of Fermat square bands from explicit source values.

Source-sequence authentication belongs to the caller.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

from number_compiler.arithmetic.automata.program_word import (
    CanonicalWord,
    validate_word,
)
from number_compiler.sequences.power_numbers.fermat_signed_reducer import (
    MAX_FERMAT_FOLD_WIDTH,
    validate,
)

MAX_FERMAT_SQUARE_LIMB_PRODUCTS = 1_000_000


@dataclass(frozen=True, slots=True)
class FermatSquareBand:
    """Low bits of a caller-supplied square, with separately counted work.

    The source is an arithmetic input. This packet does not authenticate its
    position in a Pépin orbit or authorize a primality conclusion.
    """

    signed: int
    canonical: int | None
    seam_carry: int
    carry_widened_limbs: int
    normalization_bits: int
    limb_products: int
    diagonals: int
    source_limbs_read: int
    source_limbs_touched: int


def all_ones_square_seam(source: CanonicalWord, *, limb_bits: int = 16) -> int:
    """Summarize the seam carry of one authenticated run of all-one limbs.

    Word authentication establishes the repeated digit grammar. The owner of
    the word remains responsible for establishing its sequence provenance.
    """
    validate_word(source)
    if type(limb_bits) is not int or not 1 <= limb_bits <= 16:
        raise ValueError("limb width must be between 1 and 16")
    mask = (1 << limb_bits) - 1
    if source.run_count != 1 or source.symbol != mask:
        raise ValueError("square seam requires one run of all-one limbs")
    return source.length * mask - 1


def project_fermat_square_low(
    source: int | CanonicalWord,
    width: int,
    bits: int,
    *,
    canonical: bool = True,
    max_limb_products: int = MAX_FERMAT_SQUARE_LIMB_PRODUCTS,
) -> FermatSquareBand:
    """Project a canonical square through a negacyclic seam without squaring it.

    Carry intervals widen until the entire possible inlet gives the same
    carry. Leading windows determine the one canonical-normalization bit.
    Full source copying, touched limbs, and limb products are counted
    separately. The caller must independently authenticate the source.
    """
    if type(canonical) is not bool:
        raise TypeError("canonical selection must be a Boolean")
    if type(width) is not int or width < 1:
        raise ValueError("square band width must be a positive exact integer")
    if type(bits) is not int or not 1 <= bits <= width or bits > MAX_FERMAT_FOLD_WIDTH:
        raise ValueError("square band precision must be within the source width")
    if (
        type(max_limb_products) is not int
        or not 0 <= max_limb_products <= MAX_FERMAT_SQUARE_LIMB_PRODUCTS
    ):
        raise ValueError("invalid square band limb-product budget")
    if type(source) is CanonicalWord:
        seam = all_ones_square_seam(source)
        if width != 16 * source.length:
            raise ValueError("all-one limb word does not match the square width")
        mask = (1 << bits) - 1
        return FermatSquareBand(
            3 & mask, (4 & mask) if canonical else None, seam, 0, 0, 0, 0, 0, 0
        )
    if type(source) is not int:
        raise TypeError("square band source must be an exact integer or word")
    validate(width, source)
    block = 1 << width
    if not 0 <= source <= block:
        raise ValueError("square band requires a canonical Fermat residue")
    if source == block:
        return FermatSquareBand(0, 1 if canonical else None, 0, 0, 0, 0, 0, 0, 0)

    limb_bits = 16 if width % 16 == 0 else 8 if width % 8 == 0 else 1
    radix = 1 << limb_bits
    limb_mask = radix - 1
    count = width // limb_bits
    raw = source.to_bytes((width + 7) // 8, "little")
    if limb_bits == 1:
        limbs = tuple((raw[i // 8] >> (i % 8)) & 1 for i in range(count))
    else:
        size = limb_bits // 8
        limbs = tuple(
            int.from_bytes(raw[i : i + size], "little")
            for i in range(0, len(raw), size)
        )
    products = 0
    touched: set[int] = set()
    widest = 0

    @lru_cache(None)
    def diagonal(position: int) -> int:
        nonlocal products
        first = max(0, position - count + 1)
        last = min(count - 1, position // 2)
        work = max(0, last - first + 1)
        if products + work > max_limb_products:
            raise ValueError("Fermat square band limb-product budget exceeded")
        products += work
        total = 0
        for left in range(first, last + 1):
            right = position - left
            touched.add(left)
            touched.add(right)
            product = limbs[left] * limbs[right]
            total += product if left == right else 2 * product
        return total

    def inlet(boundary: int) -> int:
        nonlocal widest
        known = 0
        for position in range(boundary, -1, -1):
            if position < boundary:
                known = known * radix + diagonal(position)
            shift = limb_bits * (boundary - position)
            lower = known >> shift
            upper = (known + (count * limb_mask if position else 0)) >> shift
            if lower == upper:
                widest = max(widest, boundary - position)
                return lower
        raise ArithmeticError("square band carry did not converge at its origin")

    def window(start: int, length: int) -> int:
        boundary, offset = divmod(start, limb_bits)
        value = inlet(boundary)
        cells = (length + offset + limb_bits - 1) // limb_bits
        for position in range(cells):
            value += diagonal(boundary + position) << (limb_bits * position)
        return (value >> offset) & ((1 << length) - 1)

    seam = inlet(count)
    high = seam
    for position in range((bits + limb_bits - 1) // limb_bits):
        high += diagonal(count + position) << (limb_bits * position)
    modulus = 1 << bits
    low = window(0, bits)
    signed = (low - high) % modulus
    normalized = None
    leading = 0
    if canonical:
        leading = min(16, width)
        while True:
            low_leading = window(width - leading, leading)
            high_leading = window(2 * width - leading, leading)
            if low_leading != high_leading or leading == width:
                break
            leading = min(2 * leading, width)
        normalized = (signed + (low_leading < high_leading)) % modulus
    return FermatSquareBand(
        signed,
        normalized,
        seam,
        widest,
        leading,
        products,
        diagonal.cache_info().currsize,
        count,
        len(touched),
    )
