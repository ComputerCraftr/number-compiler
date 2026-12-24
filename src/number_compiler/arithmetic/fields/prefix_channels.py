"""Select a bounded count from already admitted, typed prefix guards.

This value-level selector grants no source or repeat authority. Family owners
must supply the certified copy horizon and the applicable safety effects.
"""

from dataclasses import dataclass
from enum import Enum

from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety


class PrefixMarginUnit(Enum):
    WIDTH = "width"
    DECIMAL_DIGIT = "decimal-digit"
    BINARY_BIT = "binary-bit"
    TWO_ADIC = "two-adic"


class GuardPrecision(Enum):
    EXACT = "exact"
    CONSERVATIVE = "conservative"


@dataclass(frozen=True, slots=True)
class PrefixChannel:
    """One family-supplied margin and its separately certified horizon."""

    name: str
    unit: PrefixMarginUnit
    balance: int
    effect: PrefixSafety
    certified_copies: int
    precision: GuardPrecision

    def __post_init__(self) -> None:
        if type(self.name) is not str or not self.name:
            raise ValueError("prefix channel requires a name")
        if type(self.unit) is not PrefixMarginUnit:
            raise TypeError("prefix channel requires a typed margin unit")
        if type(self.balance) is not int or self.balance < 0:
            raise ValueError("prefix channel balance must be nonnegative")
        if type(self.effect) is not PrefixSafety:
            raise TypeError("prefix channel requires a prefix safety effect")
        if type(self.certified_copies) is not int or self.certified_copies < 0:
            raise ValueError("prefix channel horizon must be nonnegative")
        if type(self.precision) is not GuardPrecision:
            raise TypeError("prefix channel requires a precision")


def prefix_channel_count(
    effect: PrefixSafety, balance: int, certified: int, requested: int
) -> int:
    """Count the admitted prefix for already-validated channel values."""
    horizon = min(certified, requested)
    failure = effect.first_failing_copy(balance, horizon)
    return horizon if failure is None else failure


@dataclass(frozen=True, slots=True)
class PrefixChannelPolicy:
    """Prevalidated unit, effect, and precision for a source-issued channel."""

    unit: PrefixMarginUnit
    effect: PrefixSafety
    precision: GuardPrecision

    def __post_init__(self) -> None:
        if type(self.unit) is not PrefixMarginUnit:
            raise TypeError("prefix channel requires a typed margin unit")
        if type(self.effect) is not PrefixSafety:
            raise TypeError("prefix channel requires a prefix safety effect")
        if type(self.precision) is not GuardPrecision:
            raise TypeError("prefix channel requires a precision")

    def count_certified(self, certified: int, requested: int, clock: int) -> int:
        """Intersect an already source-certified capacity with two horizons.

        The issuer must have proved every copy through ``certified`` safe;
        unlike ``count``, this method does not derive that capacity from an effect.
        """
        return min(certified, requested, clock)

    def count(self, balance: int, certified: int, requested: int) -> int:
        """Select from validated source values without allocating a receipt."""
        return prefix_channel_count(self.effect, balance, certified, requested)


@dataclass(frozen=True, slots=True)
class PrefixSelection:
    """Selection within the requested and family-certified horizons."""

    copies: int
    channel_limits: tuple[tuple[str, int, GuardPrecision], ...]


@dataclass(frozen=True, slots=True)
class PhysicalPrefixClock:
    """Physical tick accounting for an already source-admitted selection.

    Tick duration is independent of every channel's balance and unit. The
    family issuer must establish the duration for each selected copy.
    """

    selection: PrefixSelection
    ticks_per_copy: int
    tick_budget: int

    def __post_init__(self) -> None:
        if type(self.selection) is not PrefixSelection:
            raise TypeError("physical clock requires a typed prefix selection")
        if type(self.selection.copies) is not int or self.selection.copies < 0:
            raise ValueError("physical clock requires a nonnegative copy count")
        if type(self.ticks_per_copy) is not int or self.ticks_per_copy < 1:
            raise ValueError("physical clock needs a positive copy duration")
        if type(self.tick_budget) is not int or self.tick_budget < 0:
            raise ValueError("physical clock needs a nonnegative tick budget")
        if self.physical_ticks > self.tick_budget:
            raise ValueError("selected prefix exceeds its physical tick budget")

    @property
    def physical_ticks(self) -> int:
        return self.selection.copies * self.ticks_per_copy


def intersect_prefix_limits(requested: int, first: int, second: int) -> int:
    """Value kernel for already-validated nonnegative count horizons."""
    return min(requested, first, second)


def select_prefix_channels(
    channels: tuple[PrefixChannel, ...], requested: int
) -> PrefixSelection:
    """Intersect channel limits without scanning action occurrences."""
    if type(requested) is not int or requested < 0:
        raise ValueError("requested copies must be a nonnegative integer")
    if type(channels) is not tuple or not channels:
        raise ValueError("at least one prefix channel is required")
    if any(type(channel) is not PrefixChannel for channel in channels):
        raise TypeError("prefix selection requires typed channels")
    if len({channel.name for channel in channels}) != len(channels):
        raise ValueError("prefix channel names must be unique")
    limits: list[tuple[str, int, GuardPrecision]] = []
    for channel in channels:
        limit = prefix_channel_count(
            channel.effect, channel.balance, channel.certified_copies, requested
        )
        limits.append((channel.name, limit, channel.precision))
    return PrefixSelection(min(limit for _, limit, _ in limits), tuple(limits))
