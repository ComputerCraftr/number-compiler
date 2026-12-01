"""Contract a bounded binary Lucas selection against a finite phase response."""

from __future__ import annotations

from dataclasses import dataclass
from enum import StrEnum

from number_compiler.arithmetic.contracts.input_validation import require_integer

MAX_PHASE_BITS = 4096


class WidthChannel(StrEnum):
    WIDTH = "width"
    BIRTH = "birth"
    SHRINK = "shrink"

    def select(self, change: int) -> int:
        if self is WidthChannel.BIRTH:
            return max(0, change)
        if self is WidthChannel.SHRINK:
            return max(0, -change)
        return change


@dataclass(frozen=True, slots=True)
class SelectedWidth:
    """A source-issued mod-nine response, with physical work kept separate."""

    residue_mod9: int | None
    physical_admission_steps: int
    physical_post_admission_steps: int = 0
    reason: str | None = None
    physical_admission_digits: int | None = None
    source_port_layers: int | None = None
    source_guard_nodes: int | None = None


@dataclass(frozen=True, slots=True)
class LucasPhaseDemand:
    """Select physical transitions t below horizon by required and excluded bits."""

    horizon: int
    required: int = 0
    forbidden: int = 0

    def __post_init__(self) -> None:
        for value in (self.horizon, self.required, self.forbidden):
            require_integer(value, "Lucas phase coordinate", 0)
            if value.bit_length() > MAX_PHASE_BITS:
                raise ValueError("Lucas phase coordinate exceeds 4096 bits")
        if self.required & self.forbidden:
            raise ValueError("required and excluded Lucas phase bits overlap")

    def contains(self, tick: int) -> bool:
        return (
            0 <= tick < self.horizon
            and (tick & self.required) == self.required
            and not (tick & self.forbidden)
        )

    @property
    def empty(self) -> bool:
        return self.required >= self.horizon

    def masses(
        self, period: int, *, modulus: int | None = None, cap: int | None = None
    ) -> tuple[int, ...]:
        """Count selected coordinates by phase using a full block and a clipped one."""
        require_integer(period, "phase period", 1, 36)
        if (modulus is None) == (cap is None):
            raise ValueError("phase masses require a modulus or saturation cap")
        if modulus is not None:
            require_integer(modulus, "phase mass modulus", 2, 64)
        if cap is not None:
            require_integer(cap, "phase mass cap", 1, 64)
        zero = (0,) * period
        if self.empty:
            return zero

        def join(
            left: tuple[int, ...], right: tuple[int, ...], shift: int
        ) -> tuple[int, ...]:
            joined = (left[i] + right[(i - shift) % period] for i in range(period))
            if modulus is not None:
                return tuple(value % modulus for value in joined)
            assert cap is not None
            return tuple(min(cap, value) for value in joined)

        full = (1,) + zero[1:]
        prefix = zero
        shift = 1 % period
        horizon, required, forbidden = self.horizon, self.required, self.forbidden
        # At bit i, full covers [0, 2**i) and prefix clips that block at
        # horizon mod 2**i. The right half shifts every phase by 2**i.
        while horizon:
            left = full if not required & 1 else zero
            right = full if not forbidden & 1 else zero
            if horizon & 1:
                prefix = join(left, prefix if not forbidden & 1 else zero, shift)
            elif required & 1:
                prefix = zero
            full = join(left, right, shift)
            shift = (2 * shift) % period
            horizon >>= 1
            required >>= 1
            forbidden >>= 1
        return prefix


def hermite_ninth_root(
    demand: LucasPhaseDemand, seed_mod9: int, multiplier: int
) -> tuple[int, ...]:
    """Selected weighted coefficient in F2[z]/(z**6 + z**3 + 1).

    The source must justify the residue action y -> multiplier*y mod 9.
    Its period divides six for the admitted units. The extra z**t factor
    has period nine, so 18 phase masses suffice for the combined response.
    """
    require_integer(seed_mod9, "seed residue", 0, 8)
    if multiplier not in (2, 5):
        raise ValueError("unsupported ninth-root residue multiplier")
    required = demand.required % 9
    polynomial = 0
    for tick, parity in enumerate(demand.masses(18, modulus=2)):
        if parity:
            residue = (seed_mod9 * pow(multiplier, tick, 9)) % 9
            polynomial ^= 1 << ((tick - required + residue) % 9)
    for degree in range(8, 5, -1):
        if polynomial & (1 << degree):
            polynomial ^= (1 << degree) | (1 << (degree - 3)) | (1 << (degree - 6))
    return tuple((polynomial >> i) & 1 for i in range(6))
