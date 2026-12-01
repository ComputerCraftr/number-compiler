"""Project exact carry windows from an authenticated signed fold action."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.carry.signed_weighted_carry import WideSignedCarryAction
from number_compiler.arithmetic.fields.walsh import WalshH5
from number_compiler.sequences.power_numbers.source_matrix import PORT_BOUNDARIES


@dataclass(frozen=True, slots=True)
class SignedFoldBirthWindow:
    """An exact *spatial* birth window, not a source-authenticated prime proof."""

    sign: int
    width: int
    start: int
    birth_parity_mask: int
    carry_parity_mask: int
    carries: tuple[int, ...]
    digits: tuple[int, ...]
    births: tuple[int, ...]

    def __post_init__(self) -> None:
        if any(
            type(value) is not int
            for value in (
                self.sign,
                self.width,
                self.start,
                self.birth_parity_mask,
                self.carry_parity_mask,
            )
        ):
            raise TypeError("signed-fold geometry and masks require exact integers")
        if any(
            type(values) is not tuple
            for values in (self.carries, self.digits, self.births)
        ):
            raise TypeError("signed-fold witnesses must be tuples")
        if self.sign not in (-1, 1) or self.width < 1:
            raise ValueError("invalid signed-fold birth window")
        if self.start < 0 or self.start + len(self.births) > self.width:
            raise ValueError("invalid signed-fold window range")
        if not 1 <= len(self.births) <= 64:
            raise ValueError("only finite 1..64-cell windows are admitted")
        if (len(self.digits), len(self.carries)) != (
            len(self.births),
            len(self.births) + 1,
        ):
            raise ValueError("incomplete signed-fold birth witnesses")
        mask = (1 << len(self.births)) - 1
        if (
            not 0 <= self.birth_parity_mask <= mask
            or not 0 <= self.carry_parity_mask <= mask
        ):
            raise ValueError("signed-fold parity mask exceeds demand")
        if type(self.carries[-1]) is not int:
            raise TypeError("signed-fold witnesses require exact integers")
        for i, birth in enumerate(self.births):
            digit = self.digits[i]
            if (
                type(birth) is not int
                or type(digit) is not int
                or type(self.carries[i]) is not int
            ):
                raise TypeError("signed-fold witnesses require exact integers")
            signed_minus_one = self.sign == -1 and self.start + i == 0 and digit == -1
            if digit not in (0, 1) and not signed_minus_one:
                raise ValueError("invalid signed-fold output digit")
            if birth != self.carries[i] - 2 * self.carries[i + 1]:
                raise ValueError("unauthenticated carry-cochain birth")
            if birth & 1 != (self.birth_parity_mask >> i) & 1:
                raise ValueError("incorrect signed-fold birth parity")
            if self.carries[i] & 1 != (self.carry_parity_mask >> i) & 1:
                raise ValueError("incorrect signed-fold carry parity")
        if self.birth_parity_mask != self.carry_parity_mask:
            raise ValueError("binary carry-birth parity identity failed")

    @property
    def h5(self) -> WalshH5:
        """Exact finite projection, derived only when the consumer requests it."""
        return WalshH5.from_mask(self.birth_parity_mask, len(self.births))

    @property
    def first_halo_carries(self) -> tuple[int, ...]:
        """Only the carry boundaries covered by the requested window."""
        return tuple(
            self.carries[position - self.start]
            for position in PORT_BOUNDARIES
            if self.start <= position <= self.start + len(self.births)
        )


def demand_signed_birth_window(
    action: WideSignedCarryAction, *, start: int = 0, length: int = 64
) -> SignedFoldBirthWindow:
    """Project exact carry parity and H5 from a signed-fold SLP.

    ``WideSignedCarryAction`` verifies the signed cyclic seam.  This routine
    additionally checks every demanded cochain identity, but does *not*
    certify that its input coefficients came from the Fermat/Mersenne power.
    """
    if type(action) is not WideSignedCarryAction:
        raise TypeError("signed-fold demand requires the exact carry action")
    digits, carries = action.checked_band(start, length)
    births = tuple(carries[i] - 2 * carries[i + 1] for i in range(length))
    mask = sum((birth & 1) << i for i, birth in enumerate(births))
    return SignedFoldBirthWindow(
        action.sign,
        action.width,
        start,
        mask,
        mask,
        carries,
        digits,
        births,
    )
