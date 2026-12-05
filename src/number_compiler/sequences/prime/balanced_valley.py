"""Bounded, source-owned balanced valley histogram over a prime interval.

The physical valley consists of descending half-runs, a zero separator,
then ascending half-runs in units-first multiplication order.  This is not
an ordered hexadecimal row or a chronological matrix action.  The source
constructs an exact binomial support integer; its acquisition is charged and
is not claimed to be sublinear in the endpoint.
"""

from __future__ import annotations

from math import comb, gcd, prod
from typing import TYPE_CHECKING, Self

from number_compiler.resources.owned_memo import LedgerReservation

if TYPE_CHECKING:
    from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG


def _fresh(rank: CoprimeRankDAG, lower: int, upper: int, old: int) -> int:
    rank.charge_many(
        max(1, min(lower, upper - lower)), upper * max(1, upper.bit_length())
    )
    value = comb(upper, lower)
    rank.charge_many(1, value.bit_length() + old.bit_length())
    divisor = gcd(value, old)
    while divisor > 1:
        rank.charge_many(2, value.bit_length() + 2 * divisor.bit_length())
        value //= divisor
        divisor = gcd(value, divisor)
    return value


def _primorial(rank: CoprimeRankDAG, n: int) -> int:
    if n == 1:
        return 1
    mid = (n + 1) // 2
    old = _primorial(rank, mid)
    fresh = _fresh(rank, mid, n, old)
    rank.charge_many(1, old.bit_length() + fresh.bit_length())
    return old * fresh


def _slice_product(rank: CoprimeRankDAG, start: int, count: int, modulus: int) -> int:
    """Product of an integer interval modulo the retained support."""
    rank.charge_many(count, count * (start + count).bit_length())

    def fold(first: int, length: int) -> int:
        if length <= 32:
            return prod(range(first, first + length)) % modulus
        half = length // 2
        return fold(first, half) * fold(first + half, length - half) % modulus

    return fold(start, count)


class BalancedValleyBand:
    """One supplied valley inlet bound to an existing prime rank owner.

    Only the sufficient full-run/zero-reset guard is admitted.  The product
    certifies exactly the primes in (lower, upper]; it is not a prime tape.
    The center is a lower bound, not an exact terminal zero count.
    """

    def __init__(
        self,
        rank: CoprimeRankDAG,
        histogram: tuple[int, ...],
        lower: int,
        upper: int,
        center: int,
    ) -> None:
        if (
            type(histogram) is not tuple
            or len(histogram) != 15
            or any(type(x) is not int or x < 0 for x in histogram)
            or any(type(x) is not int for x in (lower, upper, center))
            or lower < 5
            or not lower <= upper <= 2 * lower
            or center < 0
        ):
            raise ValueError("invalid balanced valley source")
        rank.charge()
        width = (upper.bit_length() + 3) // 4
        if lower != upper and (min(histogram) < 2 * width or center < width):
            raise ValueError("balanced valley guard does not cover this band")
        self._rank = rank
        self._identity = rank.factor_source_identity()
        self._histogram = histogram
        self._lower, self._upper, self._center = lower, upper, center
        self._owner = rank.ledger.register(
            f"prime-balanced-valley-{rank.ledger.owner_count}", "source image"
        )
        self._reservation = LedgerReservation(rank.ledger, self._owner)
        self._closed = False
        self._first: int | None = None
        self._last: int | None = None
        self._first_done = self._last_done = False
        try:
            # Conservative word-cell allowance for support, binomial operands,
            # and the deepest balanced product tree used by label selection.
            cells = 32 + (16 + 4 * upper.bit_length()) * ((upper + 63) // 64)
            cells += sum((x.bit_length() + 63) // 64 for x in histogram)
            cells += (center.bit_length() + 63) // 64
            if (
                rank.max_states is not None
                and rank.ledger.nodes + cells > rank.max_states
            ):
                raise ValueError("prime state budget exceeded (--max-prime-states)")
            self._reservation.reserve(nodes=cells)
            self._product = (
                1
                if lower == upper
                else _fresh(rank, lower, upper, _primorial(rank, lower))
            )
            self._binding = (histogram, lower, upper, center, self._product)
        except BaseException:
            self._reservation.close()
            rank.ledger.mark_disposed(self._owner)
            raise

    def _check(self) -> None:
        if self._closed or not self._rank.is_current_factor_source(self._identity):
            raise ValueError("balanced valley source is closed or changed")
        if self._binding != (
            self._histogram,
            self._lower,
            self._upper,
            self._center,
            self._product,
        ):
            raise ValueError("balanced valley source binding changed")
        self._rank.charge()

    def endpoint(self) -> tuple[int, ...]:
        """Return nonzero digit counts after the complete guarded interval."""
        self._check()
        self._rank.charge_many(15, self._product.bit_length())
        multiplier = self._product % 15
        result = [0] * 15
        for digit, count in enumerate(self._histogram, 1):
            result[(multiplier * digit - 1) % 15] = count
        return tuple(result)

    def center_lower_bound(self) -> int:
        self._check()
        return self._center

    def _label(self, first: bool) -> int | None:
        self._check()
        if self._product == 1:
            return None
        lo, hi, support = self._lower + 1, self._upper, self._product
        while lo < hi:
            mid = (lo + hi) // 2
            self._rank.charge_many(1, support.bit_length())
            left = gcd(support, _slice_product(self._rank, lo, mid - lo + 1, support))
            if first:
                if left > 1:
                    hi, support = mid, left
                else:
                    lo = mid + 1
            elif left == support:
                hi = mid
            else:
                lo, support = mid + 1, support // left
        if support != lo:
            raise RuntimeError("balanced support label invariant failed")
        return lo

    def first_label(self) -> int | None:
        self._check()
        if not self._first_done:
            self._first = self._label(True)
            self._first_done = True
        return self._first

    def last_label(self) -> int | None:
        self._check()
        if not self._last_done:
            self._last = self._label(False)
            self._last_done = True
        return self._last

    def close(self) -> None:
        if not self._closed:
            self._reservation.close()
            self._rank.ledger.mark_disposed(self._owner)
            self._closed = True

    def __enter__(self) -> Self:
        self._check()
        return self

    def __exit__(self, exc_type: object, exc: object, traceback: object) -> None:
        self.close()
