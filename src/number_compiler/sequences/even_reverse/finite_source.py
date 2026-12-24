"""Bounded finite source admission for an existing radix-marked owner.

This describes a finite integer word only. Fixed rational markers stay with
its caller; repeating and irrational tails need their own issued boundaries.
"""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse import core


@dataclass(frozen=True, slots=True)
class FiniteRadixAdmission:
    """First physical value and its canonical bounded finite chart, if it fits."""

    first: int
    cells: bytes | None


def admit_finite_radix_source(
    seed: int,
    radix: int,
    multiplier: int,
    max_bits: int,
    max_cells: int,
    *,
    scratch_ledger: object | None = None,
    scratch_owner: int | None = None,
) -> FiniteRadixAdmission:
    """Scan the source once, retaining exact scalar cap/refusal checks.

    The source digits are produced least-significant first. Leading zeros in
    their reversed chart are omitted, while internal zeros are preserved.
    An oversized chart returns the already completed physical first step.
    """
    require_integer(seed, "seed", 0)
    require_integer(radix, "radix", 4)
    require_integer(multiplier, "multiplier", 2)
    require_integer(max_bits, "max bits", 1)
    require_integer(max_cells, "max cells", 1)
    if radix % 2 or radix % multiplier:
        raise ValueError("radix must be even and divisible by the multiplier")
    if seed.bit_length() > max_bits:
        raise BudgetExhausted("state bit budget exceeded")
    if max_cells not in (32, 256):
        raise ValueError("unsupported finite source geometry")
    if max_cells == 256:
        from number_compiler.resources.ledger import ResourceLedger
        from number_compiler.sequences.even_reverse.wide_h_scratch import (
            WIDE_SCRATCH_NODES,
        )

        if not isinstance(scratch_ledger, ResourceLedger) or scratch_owner is None:
            raise ValueError(
                "wide finite source requires an active scratch reservation"
            )
        scratch_ledger.check_store_capacity(scratch_owner, 0, WIDE_SCRATCH_NODES)
    digits = bytearray()
    started = False
    overflow = False

    def observe(digit: int) -> None:
        nonlocal started, overflow
        if not started:
            if digit == 0:
                return
            started = True
        if len(digits) < 2 * max_cells:
            digits.append(digit)
        else:
            overflow = True

    try:
        first = core.bounded_step(
            seed, radix, multiplier, max_bits, _observe_digit=observe
        )
        if not started or overflow:
            return FiniteRadixAdmission(first, None)
        # Compact source digits in-place, then reverse the resulting pair order.
        # The odd low-end digit becomes the final high chart cell.  Writes never
        # overtake unread digits, so no second mutable digit workspace is needed.
        width = len(digits)
        read = width % 2
        written = read
        while read < width:
            digits[written] = digits[read + 1] + radix * digits[read]
            read += 2
            written += 1
        del digits[written:]
        digits.reverse()
        return FiniteRadixAdmission(first, bytes(digits))
    finally:
        digits.clear()
