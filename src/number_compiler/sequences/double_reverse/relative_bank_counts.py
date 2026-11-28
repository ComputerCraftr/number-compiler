"""Finite observation counts from two already-admitted relative source rails."""

from math import gcd, lcm
from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.decimal_pair_partition import (
    decimal_pair_partition,
)

from .relative_stencil import relative_digit
from .temporal_hashlife_borders import growth_ports

if TYPE_CHECKING:
    from .protected_temporal_bank import RelativePairAction


def rail_digit(
    word: tuple[int, ...], entry: int, shift: int, block_ticks: int, tick: int
) -> int:
    """Apply one source lane with the caller's authenticated physical offset."""
    blocks, remainder = divmod(tick, block_ticks)
    return relative_digit(word, entry + shift * blocks, remainder)


def periodic_pair_weights(
    left: tuple[int, ...], right: tuple[int, ...], extent: int
) -> tuple[list[int], int]:
    """Count pair sums and carry XOR over synchronized periodic residues."""
    lsize, rsize = len(left), len(right)
    sums = [0] * 19
    xor = 0
    common = gcd(lsize, rsize)
    ring = rsize // common
    if common == min(lsize, rsize):
        # Every residue of the longer rail selects one shorter-rail residue.
        period = max(lsize, rsize)
        copies, tail = divmod(extent, period)
        for i in range(period if copies else tail):
            a, b = left[i % lsize], right[i % rsize]
            weight = copies + (i < tail)
            sums[a + b] += weight
            xor += ((a >= 5) != (b >= 5)) * weight
        return sums, xor

    copies, tail = divmod(extent, lcm(lsize, rsize))
    inverse = pow(lsize // common, -1, ring)
    supports: list[dict[int, int]] = [{} for _ in range(common)]
    for j in range(rsize if copies else min(rsize, tail)):
        digit = right[j]
        support = supports[j % common]
        coordinate = (j // common * inverse) % ring
        support[digit] = support.get(digit, 0) | (1 << coordinate)

    ring_mask = (1 << ring) - 1
    for i in range(lsize if copies else min(lsize, tail)):
        # On t = i + k*lsize, this CRT coordinate advances by one.
        digit = left[i]
        count = max(0, (tail + lsize - 1 - i) // lsize)
        start = (i // common * inverse) % ring
        interval = ((1 << count) - 1) << start
        covered = (interval & ring_mask) | (interval >> ring)
        for other, support_mask in supports[i % common].items():
            weight = (
                copies * support_mask.bit_count() + (covered & support_mask).bit_count()
            )
            sums[digit + other] += weight
            xor += ((digit >= 5) != (other >= 5)) * weight
    return sums, xor


def _atoms(
    action: "RelativePairAction", start: int, stride: int, extent: int, *, right: bool
) -> tuple[tuple[int, int], ...]:
    word, entry, shift = (
        (action.right, action.right_entry, action.right_shift)
        if right
        else (action.left, action.left_entry, action.left_shift)
    )
    block_ticks = action.block_ticks
    advance = (stride // block_ticks) * shift
    period = len(word) // gcd(len(word), advance)
    before, after = entry, entry
    if right:
        a, b = growth_ports(action.phase, start)
        before += b - a
        a, b = growth_ports(action.phase, start + 1)
        after += b - a
    return tuple(
        (
            rail_digit(word, before + i * advance, shift, block_ticks, start),
            rail_digit(word, after + i * advance, shift, block_ticks, start + 1),
        )
        for i in range(min(period, extent))
    )


def _unary_counts(
    atoms: tuple[tuple[int, int], ...], extent: int
) -> tuple[int, int, int]:
    carry = strict = weak = 0
    copies, tail = divmod(extent, len(atoms))
    for i, (digit, next_digit) in enumerate(atoms):
        weight = copies + (i < tail)
        carry += (digit >= 5) * weight
        strict += (next_digit < digit) * weight
        weak += (next_digit <= digit) * weight
    return carry, strict, weak


def relative_counts(
    action: "RelativePairAction", extent: int, result: dict[str, int]
) -> dict[str, int]:
    # A stride preserves both the within-block phase and the reflected skew.
    stride = lcm(2, action.block_ticks)
    for start in range(min(extent, stride)):
        count = (extent + stride - 1 - start) // stride
        left = _atoms(action, start, stride, count, right=False)
        right = _atoms(action, start, stride, count, right=True)
        sums, xor = periodic_pair_weights(
            tuple(d for d, _ in left), tuple(d for d, _ in right), count
        )
        result["carry_xor"] += xor
        for pair, weight in enumerate(sums):
            if weight:
                projection = decimal_pair_partition(pair)
                result[projection.band.value] += weight
                result["f5"] += weight * projection.f5
        carry, strict, weak = _unary_counts(left, count)
        result["carry_left"] += carry
        result["borrow_left_0"] += strict
        result["borrow_left_1"] += weak
        carry, strict, weak = _unary_counts(right, count)
        result["carry_right"] += carry
        result["borrow_right_0"] += strict
        result["borrow_right_1"] += weak
        birth_left, birth_right = growth_ports((action.phase + 2 * start) % 4, 1)
        result["growth_left"] += count * birth_left
        result["growth_right"] += count * birth_right
    return result
