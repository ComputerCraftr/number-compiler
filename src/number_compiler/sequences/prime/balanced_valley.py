"""Bounded, source-owned balanced valley histogram over a prime interval.

The physical valley consists of descending half-runs, a zero separator,
then ascending half-runs in units-first multiplication order.  This is not
an ordered hexadecimal row or a chronological matrix action.  The source
constructs an exact binomial support integer; its acquisition is charged and
is not claimed to be sublinear in the endpoint.
"""

from __future__ import annotations

from math import comb, gcd, prod
from typing import TYPE_CHECKING, Literal, Self

from number_compiler.resources.owned_memo import LedgerReservation

if TYPE_CHECKING:
    from number_compiler.sequences.prime.balanced_complement import ComplementaryReadout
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
    levels: list[int] = []
    while n > 1:
        levels.append(n)
        n = (n + 1) // 2
    old = 1
    for upper in reversed(levels):
        mid = (upper + 1) // 2
        fresh = _fresh(rank, mid, upper, old)
        rank.charge_many(1, old.bit_length() + fresh.bit_length())
        old *= fresh
    return old


def _slice_product(
    rank: CoprimeRankDAG, start: int, count: int, modulus: int, step: int = 1
) -> int:
    """Product of an integer interval modulo the retained support."""
    rank.charge_many(count, count * (start + step * count).bit_length())

    # Explicit postorder stack preserves the balanced product tree; both
    # stack depth and retained intermediate count are logarithmic in count.
    pending = [(start, count, False)]
    values: list[int] = []
    while pending:
        first, length, combine = pending.pop()
        if combine:
            right, left = values.pop(), values.pop()
            values.append(left * right % modulus)
        elif length <= 32:
            values.append(prod(range(first, first + step * length, step)) % modulus)
        else:
            half = length // 2
            pending.append((first, length, True))
            pending.append((first + step * half, length - half, False))
            pending.append((first, half, False))
    return values[0]


class BalancedValleySource:
    """Rank-owner interface for issuing a physical valley source."""

    dag: CoprimeRankDAG

    def balanced_valley(
        self, histogram: tuple[int, ...], lower: int, upper: int, center: int
    ) -> BalancedValleyBand:
        """Issue one guarded valley interval; the caller closes the band.

        Histogram counts correspond to digits 1 through F, and center is a
        certified lower bound on zeros. Unsupported physical inlets refuse;
        they do not authenticate an ordinary prime-observation recurrence.
        """
        return BalancedValleyBand(self.dag, histogram, lower, upper, center)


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
        # Three immutable slots for all/inert/split. Zero means uncomputed;
        # None records a checked empty branch, and a positive value is a label.
        self._first: tuple[int | None, ...] = (0, 0, 0)
        self._last: tuple[int | None, ...] = (0, 0, 0)
        self._inert: int | None = None
        self._split: int | None = None
        self._branch_binding: tuple[int | None, int | None] = (None, None)
        self._label_binding: tuple[tuple[int | None, ...], tuple[int | None, ...]] = (
            self._first,
            self._last,
        )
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
            self._binding: tuple[tuple[int, ...], int, int, int, int] | None = (
                histogram,
                lower,
                upper,
                center,
                self._product,
            )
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
        if self._branch_binding != (self._inert, self._split):
            raise ValueError("balanced valley branch binding changed")
        if self._label_binding != (self._first, self._last):
            raise ValueError("balanced valley label binding changed")
        self._rank.charge()

    def _support(self, branch: Literal["all", "inert", "split"]) -> int:
        if branch not in ("all", "inert", "split"):
            raise ValueError("invalid balanced valley branch")
        if branch == "all":
            return self._product
        if self._inert is None:
            first = self._lower + 1 + (3 - self._lower - 1) % 4
            count = max(0, (self._upper - first) // 4 + 1)
            if self._product == 1:
                inert = 1
            else:
                candidates = _slice_product(self._rank, first, count, self._product, 4)
                self._rank.charge_many(1, 2 * self._product.bit_length())
                inert = gcd(self._product, candidates)
            self._inert, self._split = inert, self._product // inert
            self._branch_binding = (self._inert, self._split)
        selected = self._inert if branch == "inert" else self._split
        if selected is None:
            raise RuntimeError("balanced valley branch was not issued")
        return selected

    def endpoint(
        self, branch: Literal["all", "inert", "split"] = "all"
    ) -> tuple[int, ...]:
        """Return nonzero digit counts after the complete guarded interval."""
        self._check()
        support = self._support(branch)
        self._rank.charge_many(15, support.bit_length())
        multiplier = support % 15
        result = [0] * 15
        for digit, count in enumerate(self._histogram, 1):
            result[(multiplier * digit - 1) % 15] = count
        return tuple(result)

    def center_lower_bound(self) -> int:
        self._check()
        return self._center

    def _label(self, first: bool, support: int) -> int | None:
        if support == 1:
            return None
        lo, hi = self._lower + 1, self._upper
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

    def _selected_label(
        self, branch: Literal["all", "inert", "split"], first: bool
    ) -> int | None:
        self._check()
        support = self._support(branch)
        index = ("all", "inert", "split").index(branch)
        own, other = (self._first, self._last) if first else (self._last, self._first)
        value = own[index]
        if value == 0:
            known = other[index]
            value = known if known == support else self._label(first, support)
            updated = own[:index] + (value,) + own[index + 1 :]
            if first:
                self._first = updated
            else:
                self._last = updated
            self._label_binding = (self._first, self._last)
        return value

    def first_label(
        self, branch: Literal["all", "inert", "split"] = "all"
    ) -> int | None:
        return self._selected_label(branch, True)

    def last_label(
        self, branch: Literal["all", "inert", "split"] = "all"
    ) -> int | None:
        return self._selected_label(branch, False)

    def first_complementary(
        self, branch: Literal["all", "inert", "split"] = "all"
    ) -> ComplementaryReadout | None:
        """Read one alternative-layout product at the issued first prime.

        In units-first order, paired d/15-d runs surround an F bridge and
        are followed by remaining digits in descending order. Zero digits
        are dropped. This is separate from the valley endpoint; its output
        counts and most-significant-first mod-25 matrix describe just the
        one selected physical multiplication, not a chronological product.
        """
        from number_compiler.sequences.prime.balanced_complement import (
            read_complementary,
        )

        prime = self.first_label(branch)
        if prime is None:
            return None
        width = (prime.bit_length() + 3) // 4
        count_bits = (sum(self._histogram) + width).bit_length()
        cells = 256 + 32 * (width + 2) + 32 * ((count_bits + 63) // 64)
        if (
            self._rank.max_states is not None
            and self._rank.ledger.nodes + cells > self._rank.max_states
        ):
            raise ValueError("prime state budget exceeded (--max-prime-states)")
        owner = self._rank.ledger.register(
            f"prime-balanced-complement-{self._rank.ledger.owner_count}",
            "temporary_work",
        )
        try:
            with self._rank.ledger.reservation(owner, nodes=cells):
                result = read_complementary(self._rank, prime, self._histogram)
                self._check()
                return result
        finally:
            self._rank.ledger.mark_disposed(owner)

    def close(self) -> None:
        if not self._closed:
            self._reservation.close()
            self._rank.ledger.mark_disposed(self._owner)
            self._closed = True
            self._binding = None
            self._histogram = ()
            self._product = 1
            self._inert = self._split = None
            self._branch_binding = (None, None)
            self._first = self._last = (0, 0, 0)
            self._label_binding = (self._first, self._last)

    def __enter__(self) -> Self:
        self._check()
        return self

    def __exit__(self, exc_type: object, exc: object, traceback: object) -> None:
        self.close()
