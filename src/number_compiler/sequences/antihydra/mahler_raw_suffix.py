"""Bounded raw 15-power suffix with a coupled next-step carry action."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import ordered_decimal_continuant
from number_compiler.resources.ledger import ResourceLedger


@dataclass(frozen=True, slots=True)
class RawSuffixAction:
    digits: str
    matrix_mod5: tuple[int, int, int, int]
    matrix_mod25: tuple[int, int, int, int]
    split_carry: int
    outgoing_carry: int
    next_digits: str
    next_matrix_mod5: tuple[int, int, int, int]
    next_matrix_mod25: tuple[int, int, int, int]
    work_units: int


def raw_suffix_action(
    exponent: int,
    width: int,
    split: int,
    *,
    ledger: ResourceLedger,
    max_work: int = 1_000_000,
) -> RawSuffixAction:
    """Read the zero-padded suffix and exact receiving ports of 15**exponent.

    The split counts columns from the units end. The matrices append digit+1
    from left to right. The coupled successor is one multiplication by 15.
    """
    require_integer(width, "suffix width", 7, 128)
    require_integer(exponent, "exponent", width)
    require_integer(split, "split", 1, width - 1)
    require_integer(max_work, "maximum work", 0, 1_000_000)
    if exponent.bit_length() > 4096:
        raise ValueError("raw suffix exponent exceeds 4096 bits")
    if type(ledger) is not ResourceLedger:
        raise TypeError("raw suffix requires a resource ledger")
    # The odd unit -15 has period 2**(width-4) modulo 2**width.
    phase = (exponent - width) % (1 << (width - 4))
    work = 0

    def charge(units: int) -> None:
        nonlocal work
        work += units
        if work > max_work:
            raise BlockContextBudgetExceeded("raw suffix exceeds work budget")

    def modular_power(base: int, power: int, modulus: int) -> int:
        # Charge an upper bound on binary exponentiation multiplications.
        charge(2 * power.bit_length())
        return pow(base, power, modulus)

    def matrices(
        word: str,
    ) -> tuple[tuple[int, int, int, int], tuple[int, int, int, int]]:
        charge(len(word))
        a25, b25, c25, d25 = ordered_decimal_continuant(
            (ord(symbol) - 48 for symbol in word), 25
        ).entries
        return (a25 % 5, b25 % 5, c25 % 5, d25 % 5), (a25, b25, c25, d25)

    owner = ledger.register("mahler-raw-suffix", "observer-scratch")
    with ledger.reservation(owner, nodes=16 * width + 64):
        mask = (1 << width) - 1
        charge(exponent.bit_length() + width + 8)
        if modular_power(-15, 1 << (width - 4), mask + 1) != 1:
            raise ArithmeticError("raw suffix phase period did not close")
        unit = (
            modular_power(3, width, mask + 1) * modular_power(-15, phase, mask + 1)
            & mask
        )
        if (exponent - width) & 1:
            unit = -unit & mask
        raw = 5**width * unit
        radix = 10**width
        split_radix = 10**split
        low = raw % split_radix
        high = raw // split_radix
        split_carry, next_low = divmod(15 * low, split_radix)
        outgoing_carry, next_high = divmod(
            15 * high + split_carry, radix // split_radix
        )
        following = next_high * split_radix + next_low
        if following != (15 * raw) % radix or outgoing_carry != (15 * raw) // radix:
            raise ArithmeticError("raw suffix carry endpoints disagree")
        digits = str(raw).zfill(width)
        next_digits = str(following).zfill(width)
        matrix5, matrix25 = matrices(digits)
        next5, next25 = matrices(next_digits)
        return RawSuffixAction(
            digits,
            matrix5,
            matrix25,
            split_carry,
            outgoing_carry,
            next_digits,
            next5,
            next25,
            work,
        )
