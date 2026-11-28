"""Source-free eight-step carry/Bellman atoms for transient Antihydra leaves.

Only demanded bounded source-cylinder alphabets are cached (at most 510
summaries over widths 1 through 8). The two-child lift preserves
H -> floor(3H/2) and the ordered prefix minimum.
No source occurrence, parity word, or intermediate level is retained.
"""

from __future__ import annotations

import os
from collections.abc import Callable, Mapping
from functools import lru_cache
from types import MappingProxyType
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.consumer_pullback import (
    compose_prefix_safety_values,
)
from number_compiler.arithmetic.fields.skew_transfer import SkewTransfer
from number_compiler.arithmetic.fields.two_adic import v2_positive

if TYPE_CHECKING:
    from number_compiler.resources.ledger import ResourceLedger

LEAF_BITS = 8
LEAF_GAIN = 3**LEAF_BITS
TransientFold = tuple[int, int, int, int, int, int]


def fold_transient_returns(value: int, remaining: int) -> TransientFold:
    """Fold an admitted leaf and return endpoint, safety and work totals."""
    if (
        remaining >= LEAF_BITS
        and os.environ.get("NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF") == "1"
    ):
        # The caller has already reserved the leaf's scratch and fixed its
        # physical inlet. An older or portable wheel may omit the entry point.
        from number_compiler.kernels import native_continuant_module

        if value.bit_length() + remaining <= 256:
            native = getattr(native_continuant_module(), "antihydra_leaf", None)
            if callable(native):
                folded = cast(TransientFold | None, native(value, remaining))
                if folded is not None:
                    return folded

    delta = minimum = odd = actions = operand_bits = 0
    sheet = physical_carry_sheet(LEAF_BITS) if remaining >= LEAF_BITS else ()
    while remaining >= LEAF_BITS:
        correction, local_delta, local_minimum, local_odd = sheet[value & 255]
        prior_bits = value.bit_length()
        value = (LEAF_GAIN * value - correction) >> LEAF_BITS
        minimum = min(minimum, delta + local_minimum)
        delta += local_delta
        odd += local_odd
        remaining -= LEAF_BITS
        actions += 1
        operand_bits += prior_bits + value.bit_length() + LEAF_BITS
    while remaining:
        parity = value & 1
        value = (3 * value - parity) >> 1
        delta += 2 - 3 * parity
        minimum = min(minimum, delta)
        odd += parity
        remaining -= 1
        operand_bits += value.bit_length() + 1
    return value, delta, minimum, odd, actions, operand_bits


def physical_carry_at(steps: int, residue: int) -> tuple[int, int, int, int]:
    """Compute one bounded response without allocating its full alphabet."""
    if (
        type(steps) is not int
        or not 1 <= steps <= LEAF_BITS
        or type(residue) is not int
        or not 0 <= residue < 1 << steps
    ):
        raise ValueError("invalid physical carry response")
    value = residue
    correction = delta = minimum = odd = 0
    for position in range(steps):
        parity = value & 1
        correction = 3 * correction + (parity << position)
        value = (3 * value - parity) >> 1
        delta += 2 - 3 * parity
        minimum = min(minimum, delta)
        odd += parity
    return correction, delta, minimum, odd


@lru_cache(maxsize=2)
def _repeat_guard(
    atom: int,
) -> Mapping[int, tuple[int, int, int, int, int]]:
    modulus = 1 << (3 * atom)
    inverse = pow(3**atom - (1 << atom), -1, modulus)
    return MappingProxyType(
        {
            correction * inverse % modulus: (atom, correction, delta, minimum, odd)
            for correction, delta, minimum, odd in physical_carry_sheet(atom)
        }
    )


def select_repeat_response(h: int, width: int) -> tuple[int, int, int, int, int] | None:
    """Select a bounded row for immediate use at this source seam."""
    for atom in (8, 4):
        if width < atom * 3:
            continue
        selected = _repeat_guard(atom).get(h & ((1 << (3 * atom)) - 1))
        if selected is not None:
            return selected
    return None


def repeat_defect(
    h: int, width: int, atom: int, correction: int
) -> tuple[int, int, int]:
    """Return the gain difference, signed defect, and certified prefix length."""
    factor = 3**atom - (1 << atom)
    defect = factor * h - correction
    length = width if defect == 0 else min(width, v2_positive(abs(defect)))
    return factor, defect, length


def repeat_transfer(
    h: int, width: int, selected: tuple[int, int, int, int, int]
) -> tuple[int, SkewTransfer[int], int, int, int, int] | None:
    """Construct the admitted majority transfer without evaluating an endpoint."""
    atom, correction, delta, minimum, odd = selected
    factor, _, length = repeat_defect(h, width, atom, correction)
    if length < (width + 1) // 2:
        return None
    copies, tail = divmod(length, atom)
    full_width = atom * copies
    lower = 1 << full_width
    upper = 3**full_width
    geometric, remainder = divmod(upper - lower, factor)
    if remainder:
        raise ArithmeticError("repeat geometric factor is not integral")
    offset = -correction * geometric
    low = min(0, minimum + min(0, (copies - 1) * delta)) if copies else 0
    total = copies * delta
    odd *= copies
    if tail:
        remainder_k, tail_delta, tail_minimum, tail_odd = physical_carry_at(
            tail, h & ((1 << tail) - 1)
        )
        tail_gain = 3**tail
        offset = tail_gain * offset - lower * remainder_k
        upper *= tail_gain
        lower <<= tail
        total, low = compose_prefix_safety_values(total, low, tail_delta, tail_minimum)
        odd += tail_odd
    work_bits = h.bit_length() + upper.bit_length() + offset.bit_length() + length
    return length, SkewTransfer(upper, offset, lower), odd, total, low, work_bits


def repeat_first_failure(
    h: int,
    width: int,
    balance: int,
    ledger: ResourceLedger,
    prefix: str,
    count_step: Callable[[str], None],
) -> int | None:
    """Select the first failing copy and inspect only one motif or its tail."""
    selected = select_repeat_response(h, width)
    if selected is None:
        return None
    from number_compiler.hashlife.execution.dyadic_return_runs import (
        RunArithmeticWorkspace,
    )

    scratch = RunArithmeticWorkspace.for_ledger(ledger, f"{prefix}-transient-power")
    with scratch.scope():
        try:
            scratch.require_bits(8 * (h.bit_length() + balance.bit_length() + 128))
        except BlockContextBudgetExceeded:
            return None
        atom, correction, delta, minimum, _ = selected
        _, _, length = repeat_defect(h, width, atom, correction)
        copies, tail = divmod(length, atom)
        if balance + minimum < 0:
            failing_copy = 0
        elif delta < 0:
            failing_copy = (balance + minimum) // -delta + 1
        else:
            failing_copy = copies
        selected_copy = min(failing_copy, copies)
        balance += selected_copy * delta
        limit = atom if selected_copy < copies else tail
        for offset in range(limit):
            parity = h & 1
            count_step("first_failure_leaf_steps")
            balance += 2 - 3 * parity
            if balance < 0:
                return selected_copy * atom + offset
            h = (3 * h - parity) >> 1
    return None


def evaluate_repeat_response(
    h: int,
    width: int,
    selected: tuple[int, int, int, int, int],
    require_bits: Callable[[int], None],
) -> tuple[tuple[int, int, int, int, int], int]:
    """Fold the selected row; caller owns scratch and work accounting."""
    atom, correction, block_delta, block_minimum, block_odd = selected
    require_bits(8 * (h.bit_length() + 3 * atom + 16))
    factor, defect, length = repeat_defect(h, width, atom, correction)
    repetitions, tail = divmod(length, atom)
    full_length = atom * repetitions
    require_bits(8 * (h.bit_length() + 3 * length + 64))
    upper = 3**full_length
    geometric, remainder = divmod(upper - (1 << full_length), factor)
    if remainder:
        raise ArithmeticError("repeat geometric factor is not integral")
    endpoint = h + geometric * (defect >> full_length)
    delta = repetitions * block_delta
    minimum = block_minimum + min(0, (repetitions - 1) * block_delta)
    odd_steps = repetitions * block_odd
    if tail:
        tail_k, tail_delta, tail_minimum, tail_odd = physical_carry_at(
            tail, h & ((1 << tail) - 1)
        )
        endpoint = (3**tail * endpoint - tail_k) >> tail
        delta, minimum = compose_prefix_safety_values(
            delta, minimum, tail_delta, tail_minimum
        )
        odd_steps += tail_odd
    operand_bits = (
        h.bit_length()
        + defect.bit_length()
        + endpoint.bit_length()
        + upper.bit_length()
        + length
    )
    return (length, delta, minimum, odd_steps, endpoint - 1), operand_bits


def physical_two_child_summary(
    width: int,
    correction: int,
    delta: int,
    minimum: int,
    odd: int,
    parity: int,
) -> tuple[tuple[int, int, int, int], tuple[int, int, int, int]]:
    """Return lower and upper children using one authenticated parent action."""
    if (
        any(
            type(x) is not int for x in (width, correction, delta, minimum, odd, parity)
        )
        or width < 0
        or correction < 0
        or odd < 0
        or parity not in (0, 1)
    ):
        raise ValueError("invalid physical two-child summary")
    span = 1 << width

    def child(p: int) -> tuple[int, int, int, int]:
        new_delta = delta + 2 - 3 * p
        return 3 * correction + span * p, new_delta, min(minimum, new_delta), odd + p

    return child(parity), child(1 - parity)


@lru_cache(maxsize=LEAF_BITS)
def physical_carry_sheet(steps: int) -> tuple[tuple[int, int, int, int], ...]:
    """The complete fixed-width response alphabet, with no pointed source."""
    if type(steps) is not int or not 1 <= steps <= LEAF_BITS:
        raise ValueError("physical carry sheet exceeds its finite alphabet")
    row: tuple[tuple[int, int, int, int], ...] = ((0, 0, 0, 0),)
    gain = 1
    for width in range(steps):
        modulus = 1 << width
        next_row: list[tuple[int, int, int, int] | None] = [None] * (2 * modulus)
        for residue, (correction, delta, minimum, odd) in enumerate(row):
            numerator = gain * residue - correction
            if numerator < 0 or numerator % modulus:
                raise ArithmeticError("carry sheet lost its source guard")
            parity = (numerator // modulus) & 1
            next_row[residue], next_row[residue + modulus] = physical_two_child_summary(
                width, correction, delta, minimum, odd, parity
            )
        row = tuple(x for x in next_row if x is not None)
        gain *= 3
    if len(row) != 1 << steps:
        raise ArithmeticError("physical carry sheet has an incomplete last row")
    return row
