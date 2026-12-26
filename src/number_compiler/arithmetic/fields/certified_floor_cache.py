"""Reuse a successful exact source floor while replaying its logical cost."""

from collections.abc import Callable

from number_compiler.arithmetic.fields import certified_real
from number_compiler.arithmetic.fields.certified_pi import PiOffset


def cached_certified_floor(
    entries: dict[int, tuple[int, int]],
    digits: int,
    charge: Callable[[int], None],
    issue: Callable[[Callable[[int], None]], int],
) -> int:
    """Retain only successful floor results and their complete positive charge."""
    entry = entries.get(digits)
    if entry is not None:
        value, cost = entry
        charge(cost)
        return value
    total = 0

    def metered(units: int) -> None:
        nonlocal total
        charge(units)
        total += units

    value = issue(metered)
    entries[digits] = value, total
    return value


class PiFloorCheck:
    """A query-bound independently certified π floor and its logical cost."""

    __slots__ = (
        "_source",
        "_offset",
        "_bits",
        "_radix",
        "_checker",
        "_producer",
        "_floors",
    )

    def __init__(
        self, source: PiOffset, max_state_bits: int, *, radix: int = 8
    ) -> None:
        self._source = source
        self._offset = source.offset
        self._bits = max_state_bits
        self._radix = radix
        self._checker = certified_real.certified_scaled_floor
        self._producer = vars(certified_real)["pi_scaled_floor"]
        self._floors: dict[int, tuple[int, int]] = {}

    def read(
        self,
        source: PiOffset,
        digits: int,
        max_state_bits: int,
        charge: Callable[[int], None],
        *,
        radix: int,
    ) -> int:
        if (
            source is not self._source
            or source.offset != self._offset
            or max_state_bits != self._bits
            or radix != self._radix
            or certified_real.certified_scaled_floor is not self._checker
            or vars(certified_real)["pi_scaled_floor"] is not self._producer
        ):
            raise ValueError("certified Pi floor binding changed")
        return cached_certified_floor(
            self._floors,
            digits,
            charge,
            lambda metered: self._checker(
                source, digits, max_state_bits, metered, radix=self._radix
            ),
        )
