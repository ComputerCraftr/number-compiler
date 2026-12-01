"""Demand-lazy decimal cuts of an already authenticated integer query."""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer

Charge = Callable[[int], None]
MAX_RATIONAL_BAND_DIGITS = 64


class LiteralQueryCut:
    """A cut tied to one exact index, denominator, multiplier, and decimal place.

    The source-cycle owner validates the query and retains its lease. This
    object is query-local and its lifetime must be covered by the caller's
    scratch reservation.
    """

    __slots__ = (
        "index",
        "places",
        "count",
        "denominator",
        "multiplier",
        "high",
        "_low",
        "_scale",
        "_product",
        "_quotient",
        "_limit",
        "_work",
        "_bits",
    )

    def __init__(
        self,
        index: int,
        places: int,
        count: int,
        denominator: int,
        multiplier: int,
        high: int,
        low: int,
        scale: int | None,
        max_operand_bits: int,
        charge_work: Charge,
        charge_bits: Charge,
    ) -> None:
        self.index = index
        self.places = places
        self.count = count
        self.denominator = denominator
        self.multiplier = multiplier
        self.high = high
        self._low = low
        self._scale = scale
        self._product: int | None = None
        self._quotient: int | None = None
        self._limit = max_operand_bits
        self._work = charge_work
        self._bits = charge_bits

    def _check(self, bits: int) -> None:
        if bits > self._limit:
            raise BlockContextBudgetExceeded("comma query cut exceeds operand budget")
        self._work(1)
        self._bits(bits)

    def _power(self) -> int:
        scale = self._scale
        if scale is None:
            self._check(4 * self.places + 1)
            scale = 10**self.places
            self._scale = scale
        return scale

    def compact_low(self) -> tuple[int, int]:
        """Issue the exact index low part in the fixed denominator coordinates."""
        if not self._low:
            return 0, 0
        self._check(self._low.bit_length() + self.denominator.bit_length())
        return 0, self.denominator * self._low

    def with_multiplier(self, multiplier: int) -> LiteralQueryCut:
        """Use the same authenticated decimal partition for another carry scale."""
        return LiteralQueryCut(
            self.index,
            self.places,
            self.count,
            self.denominator,
            require_integer(multiplier, "locator multiplier", 0),
            self.high,
            self._low,
            self._scale,
            self._limit,
            self._work,
            self._bits,
        )

    def quotient(self) -> int:
        """Issue U in d*M*n_low = U*10**places + v."""
        if self._quotient is not None:
            return self._quotient
        if not self._low or not self.multiplier:
            self._product = self._quotient = 0
            return 0
        self._check(
            self._low.bit_length()
            + self.denominator.bit_length()
            + self.multiplier.bit_length()
        )
        product = self._low * self.denominator * self.multiplier
        if self.places and 3 * self.places >= product.bit_length():
            quotient = 0
        else:
            scale = self._power()
            self._check(product.bit_length() + scale.bit_length())
            quotient = product // scale
        self._product, self._quotient = product, quotient
        return quotient

    def remainder_ge(self, threshold: int, complement: bool) -> bool:
        """Compare the discarded product remainder only when the carry asks."""
        threshold = require_integer(threshold, "remainder threshold", 0)
        if type(complement) is not bool:
            raise TypeError("remainder comparison direction must be boolean")
        self.quotient()
        product = self._product
        assert product is not None
        self._check(max(product.bit_length(), threshold.bit_length()))
        scale = self._scale
        if scale is None:
            # quotient() proved product < 10**places without building the scale.
            if not complement:
                return product >= threshold
            if threshold == 0:
                return False
            self._check(max(product.bit_length(), threshold.bit_length()) + 1)
            total = product + threshold
            if 3 * self.places >= total.bit_length():
                return False
            if 4 * self.places < total.bit_length():
                return True
            return total >= self._power()
        self._check(product.bit_length() + scale.bit_length())
        remainder = product % scale
        if complement:
            return scale - remainder <= threshold
        return remainder >= threshold


def literal_query_cut(
    index: int,
    places: int,
    count: int,
    denominator: int,
    multiplier: int,
    *,
    max_operand_bits: int,
    charge_work: Charge,
    charge_bits: Charge,
) -> LiteralQueryCut | None:
    """Split an authenticated literal query at one demanded decimal cut."""
    index = require_integer(index, "query index", 0)
    places = require_integer(places, "decimal cut", 0)
    count = require_integer(count, "decimal band width", 1, MAX_RATIONAL_BAND_DIGITS)
    denominator = require_integer(denominator, "locator denominator", 1)
    multiplier = require_integer(multiplier, "locator multiplier", 0)
    max_operand_bits = require_integer(max_operand_bits, "operand bit budget", 1)
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("query cut requires resource chargers")
    if index.bit_length() > max_operand_bits:
        return None
    charge_work(1)
    charge_bits(index.bit_length() + 4 * count + 1)
    if places and 3 * places >= index.bit_length():
        low, high, scale = index, 0, None
    else:
        if 4 * places + 1 > max_operand_bits:
            return None
        charge_work(1)
        charge_bits(index.bit_length() + 4 * places + 1)
        scale = 10**places
        base: int = 10**count
        tail_bit_bound = 4 * (places + count) + 1
        if (
            tail_bit_bound <= max_operand_bits
            and 3 * (places + count) < index.bit_length()
        ):
            # Discard the unused high prefix before producing the cut quotient.
            charge_work(1)
            charge_bits(index.bit_length() + tail_bit_bound)
            tail = index % (scale * base)
        else:
            tail = index
        high, low = divmod(tail, scale)
        high %= base
    return LiteralQueryCut(
        index,
        places,
        count,
        denominator,
        multiplier,
        high,
        low,
        scale,
        max_operand_bits,
        charge_work,
        charge_bits,
    )
