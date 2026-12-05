"""Demand-first contraction of a certified homogeneous 3/2 carry action.

The exact affine correction is already part of the physical transfer. Split
it algebraically, not by reconstructing chronological support. Only the
bounded terminal alphabet is decoded. Never retain a temporal parity word.
"""

from __future__ import annotations

from collections.abc import Sequence
from itertools import accumulate
from operator import mul

from .gain_coefficient import GainWork

ATOM = 8
_RADIX_POWERS = tuple(accumulate((3,) * ATOM, mul, initial=1))


def adjoint_work(width: int) -> int:
    """Return the exact charged terminal and source-free alphabet work."""
    if type(width) is not int or width < 0:
        raise ValueError("carry width must be a nonnegative integer")
    blocks, tail = divmod(width, ATOM)
    work = blocks * (ATOM + 1)
    if blocks:
        work += (1 << (ATOM + 1)) - 2
    if tail:
        work += tail + 1 + (1 << (tail + 1)) - 2
    return work


def _terminal_codes(width: int) -> dict[int, int]:
    """Fixed source-free alphabet: weighted correction -> local bit selector."""
    if not 1 <= width <= ATOM:
        raise ValueError("invalid terminal carry width")
    codes = {0: 0}
    for i in range(width):
        codes = {
            3 * k + (p << i): word + (p << i)
            for k, word in codes.items()
            for p in (0, 1)
        }
    if len(codes) != 1 << width:
        raise ArithmeticError("weighted carry alphabet is not injective")
    return codes


def contract_carry_adjoint(
    correction: int, weights: Sequence[int], precision: int, *, work: GainWork
) -> int:
    """Contract sum_i p_i * 2**i * weights[i] modulo 2**precision.

    For K=3**b*K_left+2**a*K_right, K_right is in [0,3**b-2**b].
    Reduction modulo 3**b determines it exactly, and exact division gives
    the left action. The terminal contraction is a packed dot product, not
    a loop over the source's individual parity symbols.
    """
    return contract_carry_adjoint_mod(correction, weights, 1 << precision, work=work)


def contract_carry_adjoint_mod(
    correction: int, weights: Sequence[int], modulus: int, *, work: GainWork
) -> int:
    """Same ordered transfer adjoint in any positive receiving ring."""
    if modulus < 2:
        raise ValueError("invalid carry receiving modulus")
    width = len(weights)
    if not 0 <= correction <= 3**width - (1 << width):
        raise ValueError("weighted carry outside its homogeneous transfer")
    stride = max(ATOM + 1, (modulus - 1).bit_length() + 3)
    lane_mask = (1 << stride) - 1
    result = 0
    spreaders = {
        b: (
            sum(1 << ((stride - 1) * i) for i in range(b)),
            sum(1 << (stride * i) for i in range(b)),
        )
        for b in {ATOM, width % ATOM}
        if b
    }
    alphabets: dict[int, dict[int, int]] = {}
    end = width
    while end:
        b = min(ATOM, end)
        work.charge(b + 1)
        a = end - b
        base = _RADIX_POWERS[b]
        tail = correction * pow(2, -a, base) % base
        if b not in alphabets:
            work.charge((1 << (b + 1)) - 2)
            alphabets[b] = _terminal_codes(b)
        try:
            word = alphabets[b][tail]
        except KeyError as error:
            raise ValueError("weighted carry lacks a binary terminal") from error
        correction, remainder = divmod(correction - (tail << a), base)
        if remainder or correction < 0:
            raise ArithmeticError("weighted carry split is not integral")
        # Bits of the local selector are spread into independent lanes.
        multiplier, positions = spreaders[b]
        spread = (word * multiplier) & positions
        packed = 0
        for i in range(a, end):
            packed = (packed << stride) | ((weights[i] << i) % modulus)
        result += (spread * packed >> ((b - 1) * stride)) & lane_mask
        end = a
    if correction:
        raise ArithmeticError("weighted carry has a nonzero initial seam")
    return result % modulus
