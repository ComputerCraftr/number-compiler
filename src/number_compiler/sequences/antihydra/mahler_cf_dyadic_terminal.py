"""Table-free bounded affine guards, selected by a conservative enclosure.

All returned coefficients and containment tests are exact. The dyadic
execution coordinates are scratch, never source or action identifiers.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING, Protocol

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_cf_fractional_path import (
        FractionalPath,
    )

Terminal = Callable[[int, int, int], tuple[int, int, int, int, int, int, int]]


class Ratio(Protocol):
    @property
    def numerator(self) -> int: ...

    @property
    def denominator(self) -> int: ...


def extend_dyadic(
    path: FractionalPath,
    low: Ratio,
    high: Ratio,
    horizon: int,
    terminal: Terminal,
    *,
    scale_bits: int = 62,
    max_terminal: int = 39,
) -> int:
    """Compose admitted terminals and recenter exactly on a refusal.

    The entire composition is checked against the current original rational
    interval before mutating the path. A rounding refusal does not decide a
    physical branch: the exact rational image must decide it instead.
    """
    ln = path.gain * low.numerator - path.innovation * low.denominator
    ld = path.modulus * low.denominator
    rn = path.gain * high.numerator - path.innovation * high.denominator
    rd = path.modulus * high.denominator
    if path.extent >= horizon or ln < 0 or 2 * rn > rd:
        return 0
    left = (ln << scale_bits) // ld
    right = -((-rn << scale_bits) // rd)
    gain, innovation, modulus, lower, upper, total = 1, 0, 1, 0, 1, 0
    calls = 0
    recenter = False
    while path.extent + total < horizon:
        remaining = min(max_terminal, horizon - path.extent - total)
        if recenter:
            n = 0
            recenter = False
        else:
            n, g, i, lo, hi, l2, r2 = terminal(left, right, remaining)
            calls += 1
            # If the returned enclosure straddles the next physical split,
            # the same inlet cannot certify a further branch. Recenter from
            # the exact rationals without requesting the same failed action.
            recenter = 0 < n < remaining and 3 * l2 < 1 << scale_bits < 3 * r2
        if not 0 <= n <= remaining:
            raise ArithmeticError(
                "native fractional terminal exceeded its admitted span"
            )
        if not n:
            al = gain * ln - innovation * ld
            ar = gain * rn - innovation * rd
            ad = modulus * ld
            bd = modulus * rd
            if 3 * ar <= bd:
                n, g, i, lo, hi = 1, 3, 0, 0, 2
            elif 3 * al >= ad:
                n, g, i, lo, hi = 1, 3, 1, 1, 3
            else:
                break
            l2 = ((g * al - i * ad) << (scale_bits - 1)) // ad
            r2 = -((-(g * ar - i * bd) << (scale_bits - 1)) // bd)
        left, right = l2, r2
        lower = max(g * lower, g * innovation + modulus * lo)
        upper = min(g * upper, 2 * g * innovation + modulus * hi)
        innovation = g * innovation + modulus * i
        gain *= g
        modulus <<= n
        total += n
    if total:
        if lower * ld > gain * ln or 2 * gain * rn > upper * rd:
            raise ArithmeticError("native fractional terminal lost its exact guard")
        path.lower = max(
            gain * path.lower, gain * path.innovation + path.modulus * lower
        )
        path.upper = min(
            gain * path.upper, 2 * gain * path.innovation + path.modulus * upper
        )
        path.innovation = gain * path.innovation + path.modulus * innovation
        path.gain *= gain
        path.modulus *= modulus
        path.extent += total
    return calls
