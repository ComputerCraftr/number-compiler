"""Query-local source prefix reuse for checked fixed-marker reads."""

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction

from number_compiler.arithmetic.fields.certified_floor_cache import (
    cached_certified_floor,
)
from number_compiler.arithmetic.fields.certified_real import CertifiedReal
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8.fixed_marker_check import FixedMarkerWitness


def rational_native_query_admitted(
    source: object, multiplier: int, high: int, fraction: int, bits: int, work: int
) -> bool:
    """Check the bounded rational proposal domain without loading its kernel."""
    return (
        type(source) is Fraction
        and 0 < source.numerator <= 65535
        and 1 < source.denominator <= 255
        and multiplier in (2, 3)
        and not (multiplier == 3 and source.denominator % 3 == 0)
        and 1 <= high <= 20
        and 1 <= fraction <= 24
        and bits >= 128
        and work >= 10_000
    )


def marker_whole_digits(
    value: int, divide: Callable[[int, int], tuple[int, int]] = divmod
) -> tuple[int, ...]:
    """Convert a whole marker to units-first octal; zero is empty."""
    if type(value) is not int or value < 0:
        raise ValueError("fixed-marker whole must be a nonnegative integer")
    digits: list[int] = []
    while value:
        value, digit = divide(value, 8)
        digits.append(digit)
    return tuple(digits)


@dataclass(frozen=True, slots=True)
class CheckedMarkerView:
    """One completely checked view and its per-read logical work."""

    source: Fraction | RootSeed | CertifiedReal
    max_state_bits: int
    multiplier: int
    start: int
    count: int
    work: int
    witness: FixedMarkerWitness


@dataclass(slots=True)
class FixedMarkerSourceCache:
    """Retain only source-issued prefixes within one high-support query."""

    source: Fraction | RootSeed | CertifiedReal
    max_state_bits: int
    root_whole: int | None = None
    whole_digits: tuple[int, ...] | None = None
    fractional_digits: list[int] = field(default_factory=list[int])
    rational_remainder: int | None = None
    decoded_targets: set[int] = field(default_factory=set[int])
    certified_floors: dict[int, tuple[int, int]] = field(
        default_factory=dict[int, tuple[int, int]]
    )
    last_checked: CheckedMarkerView | None = None

    def validate(self, source: Fraction | RootSeed | CertifiedReal, bits: int) -> None:
        if (
            type(source) is not type(self.source)
            or source != self.source
            or bits != self.max_state_bits
        ):
            raise ValueError("fixed-marker source cache binding changed")

    def remember_digits(self, digits: list[int], target: int) -> None:
        shared = self.fractional_digits
        if (
            shared[: min(len(shared), len(digits))]
            != digits[: min(len(shared), len(digits))]
        ):
            raise ValueError("fixed-marker cached source prefix changed")
        if len(digits) > len(shared):
            self.fractional_digits = list(digits)
        self.decoded_targets.add(target)

    def certified_floor(
        self,
        source: CertifiedReal,
        digits: int,
        charge: Callable[[int], None],
        floor: Callable[[CertifiedReal, int, int, Callable[[int], None]], int],
    ) -> int:
        """Replay a successful enclosure's logical charge without term tape."""
        return cached_certified_floor(
            self.certified_floors,
            digits,
            charge,
            lambda metered: floor(source, digits, self.max_state_bits, metered),
        )
