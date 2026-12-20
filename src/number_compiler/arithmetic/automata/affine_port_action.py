"""Ordered affine value responses. Source guard authority belongs to callers."""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Self, TypeVar

from number_compiler.arithmetic.fields.morphism_core import (
    BinaryPowerResult,
    binary_power,
)

_Forcing = TypeVar("_Forcing", int, tuple[int, ...])


def compose_affine_coefficients(
    first: tuple[int, _Forcing],
    following: tuple[int, _Forcing],
    modulus: int | None,
) -> tuple[int, _Forcing]:
    """Compose two same-shape responses; one gain scales every forcing lane."""
    first_gain, first_forcing = first
    later_gain, later_forcing = following
    if isinstance(first_forcing, int) and isinstance(later_forcing, int):
        return _compose_scalar_coefficients(
            first_gain, first_forcing, later_gain, later_forcing, modulus
        )
    if isinstance(first_forcing, tuple) and isinstance(later_forcing, tuple):
        gain = later_gain * first_gain
        forcings = (
            later_gain * earlier + later
            for earlier, later in zip(first_forcing, later_forcing, strict=True)
        )
        if modulus is None:
            return gain, tuple(forcings)
        return gain % modulus, tuple(forcing % modulus for forcing in forcings)
    raise TypeError("affine ports require the same forcing shape")


def _compose_scalar_coefficients(
    first_gain: int,
    first_forcing: int,
    later_gain: int,
    later_forcing: int,
    modulus: int | None,
) -> tuple[int, int]:
    gain = later_gain * first_gain
    forcing = later_gain * first_forcing + later_forcing
    if modulus is None:
        return gain, forcing
    return gain % modulus, forcing % modulus


def power_affine_coefficients(
    base: tuple[int, _Forcing],
    count: int,
    modulus: int,
    zero: _Forcing,
) -> BinaryPowerResult[tuple[int, _Forcing]]:
    """Power an affine response with the caller's scalar or lane-wise zero."""
    return binary_power(
        base,
        count,
        identity=(1 % modulus, zero),
        compose=lambda first, following: compose_affine_coefficients(
            first, following, modulus
        ),
    )


@dataclass(frozen=True, slots=True)
class AffinePortAction:
    modulus: int | None
    gain: int
    carry: int

    def __post_init__(self) -> None:
        if type(self.gain) is not int or type(self.carry) is not int:
            raise TypeError("affine port coefficients must be exact integers")
        modulus = self.modulus
        if modulus is not None and (
            type(modulus) is not int
            or modulus < 1
            or not 0 <= self.gain < modulus
            or not 0 <= self.carry < modulus
        ):
            raise ValueError("affine port coefficients must be reduced in their ring")

    @classmethod
    def reduced(cls, modulus: int, gain: int, carry: int) -> Self:
        if type(modulus) is not int or modulus < 1:
            raise ValueError("affine port modulus must be a positive integer")
        if type(gain) is not int or type(carry) is not int:
            raise TypeError("affine port coefficients must be exact integers")
        return cls(modulus, gain % modulus, carry % modulus)

    def apply(self, source: int) -> int:
        value = self.gain * source + self.carry
        return value if self.modulus is None else value % self.modulus

    def then(self, following: AffinePortAction) -> AffinePortAction:
        """Apply the following response after this one."""
        if self.modulus != following.modulus:
            raise ValueError("affine ports use different coefficient rings")
        gain, carry = _compose_scalar_coefficients(
            self.gain, self.carry, following.gain, following.carry, self.modulus
        )
        return AffinePortAction(self.modulus, gain, carry)

    def power(self, count: int) -> AffinePortAction:
        """Power the complete ordered response in its existing coefficient ring."""
        if type(count) is not int or count < 0:
            raise ValueError("nonnegative affine repetition required")
        if self.modulus is None:
            identity = AffinePortAction(None, 1, 0)
        elif self.carry == 0:
            return AffinePortAction.reduced(
                self.modulus, pow(self.gain, count, self.modulus), 0
            )
        else:
            gain, carry = power_affine_coefficients(
                (self.gain, self.carry), count, self.modulus, 0
            ).value
            return AffinePortAction(self.modulus, gain, carry)
        return binary_power(
            self, count, identity=identity, compose=AffinePortAction.then
        ).value


@lru_cache(maxsize=256, typed=True)
def canonical_radix_digit_response(
    radix: int, gain: int, carry: int
) -> tuple[int, ...]:
    """Return a reduced affine response row without source authority."""
    if (
        type(radix) is not int
        or not 2 <= radix <= 256
        or type(gain) is not int
        or not 0 <= gain < radix
        or type(carry) is not int
        or not 0 <= carry < radix
    ):
        raise ValueError("digit response requires reduced affine coefficients")
    return tuple((gain * digit + carry) % radix for digit in range(radix))
