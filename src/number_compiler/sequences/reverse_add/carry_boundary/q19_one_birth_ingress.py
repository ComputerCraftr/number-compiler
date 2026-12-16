"""Bounded all-inlet carry check for one authenticated decimal birth.

The input is a physical source digit word in either orientation; symmetric
pair sums are identical in both. A singleton result authorizes only the
inner carry after the first birth at the two-digit border cut. Production
use requires the explicit ``NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS=1``
opt-in. The checked physical-aperture bridge covers this first birth;
subsequent return and width transport are separate obligations.
"""

from __future__ import annotations

import os
from collections.abc import Callable
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import reverse_add as _reverse_add_keys

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_border_control import (
        CertifiedBorderGrowth,
    )
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
        BorderTile,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


def first_birth_inner_carry(
    digits: tuple[int, ...], max_inspections: int
) -> tuple[int | None, int]:
    """Return a universal carry if both source and future inlets agree.

    The source is already authenticated by the caller. Unresolved and
    unadmitted cases return ``None`` and grant no temporal authority.
    """
    width = len(digits)
    if width < 8 or max_inspections < 1:
        return None, 0
    if digits[0] + digits[-1] < 10 or max_inspections < 3:
        return None, 1
    q = digits[1] + digits[-2]
    carry, inspected, _ = first_birth_at(
        width, digits.__getitem__, q, max_inspections - 2
    )
    return carry, inspected + 2


def first_birth_at(
    width: int, digit: Callable[[int], int], q: int, max_inspections: int
) -> tuple[int | None, int, int]:
    carry = (q + 1) // 10
    prior = q % 10
    reset0 = reset1 = -1
    inspected = 0
    contracted = 0
    for i in range(2, width // 2 - 1):
        if inspected >= max_inspections:
            return None, inspected, contracted
        pair = digit(i) + digit(width - 1 - i)
        low = (pair + carry) % 10
        out0 = pair // 10
        selected = reset1 if out0 else reset0
        value = low + (prior + out0) % 10
        next0 = selected if selected >= 0 else -1 if value == 9 else int(value > 9)
        if pair == 9:
            value1 = low + (prior + 1) % 10
            reset1 = reset1 if reset1 >= 0 else -1 if value1 == 9 else int(value1 > 9)
        else:
            reset1 = next0
            contracted += 1
        reset0 = next0
        inspected += 1
        if reset0 == reset1 and reset0 >= 0:
            return reset0, inspected, contracted
        carry = (pair + carry) // 10
        prior = pair % 10
    return None, inspected, contracted


def one_birth_enabled() -> bool:
    """Read the experimental admission once at a source request boundary."""
    return os.environ.get("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS") == "1"


def bound_first_birth_inlet(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    digits: tuple[int, ...] | None,
    border: BorderTile,
    horizon: int,
    remaining: int,
    *,
    enabled: bool,
) -> tuple[int | None, int]:
    """Apply the bounded check to the receiving owner's physical source."""
    if not enabled:
        return None, 0
    if horizon < 2 or border.k != 2 or border.high // 10 + border.low % 10 < 10:
        return None, 0
    physical_width = len(digits) if digits is not None else source.output_width
    if physical_width < 8 or remaining < 1:
        return None, 0
    q = border.high % 10 + border.low // 10

    # The outer carry has already spent at least one inspection. Size
    # eligibility by the remaining interval, never by the original allowance.
    if (
        digits is owner.initial_digits
        and source is owner.initial
        and physical_width >= 16384
        and remaining >= 4096
    ):
        from number_compiler.arithmetic.contracts.block_effect import (
            BlockContextBudgetExceeded,
        )

        from .q19_birth_action import read_initial_birth, read_initial_birth_native

        shared = len(owner.arena.nodes) * 4 < min(physical_width // 2, remaining)
        read = None
        if not shared:
            read = read_initial_birth_native(owner, source, q, remaining)
        elif remaining >= 8192:
            try:
                read = read_initial_birth(owner, source, q, remaining)
            except BlockContextBudgetExceeded:
                return None, 0
        if read is not None:
            for key, value in (
                (
                    _reverse_add_keys.REVERSE_Q19_BIRTH_BLOCK_COMPOSITIONS,
                    read.compositions,
                ),
                (_reverse_add_keys.REVERSE_Q19_BIRTH_BLOCK_NODES, read.nodes),
                (
                    _reverse_add_keys.REVERSE_Q19_BIRTH_TENSOR_WORK,
                    read.coefficient_work,
                ),
                (_reverse_add_keys.REVERSE_Q19_BIRTH_CAUCHY_EVALS, read.evaluations),
                (_reverse_add_keys.REVERSE_Q19_BIRTH_NATIVE_CALLS, read.native_calls),
                (_reverse_add_keys.REVERSE_Q19_BIRTH_NATIVE_BLOCKS, read.native_blocks),
                (
                    _reverse_add_keys.REVERSE_Q19_BIRTH_NATIVE_EVALUATIONS,
                    read.native_evaluations,
                ),
                (
                    _reverse_add_keys.REVERSE_Q19_BIRTH_GUARD_CONTRACTED_ROWS,
                    read.scalar_contracted,
                ),
                (
                    _reverse_add_keys.REVERSE_Q19_BIRTH_GUARD_EVALUATED_ROWS,
                    2 * read.scalar_checked - read.scalar_contracted,
                ),
                (
                    _reverse_add_keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS,
                    read.inspected if shared else read.physical_reads,
                ),
            ):
                if value:
                    owner.ledger.bump(key, value)
            return read.carry, read.inspected

    def digit(index: int) -> int:
        if digits is not None:
            return digits[index]
        return owner.digit(source, index)

    carry, visited, contracted = first_birth_at(physical_width, digit, q, remaining)
    if visited:
        owner.ledger.bump(
            _reverse_add_keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS,
            visited,
        )
        owner.ledger.bump(
            _reverse_add_keys.REVERSE_Q19_BIRTH_GUARD_CONTRACTED_ROWS, contracted
        )
        owner.ledger.bump(
            _reverse_add_keys.REVERSE_Q19_BIRTH_GUARD_EVALUATED_ROWS,
            2 * visited - contracted,
        )
    return carry, visited


def border_inlets(
    tick: int, initial: int, guarded: int | None, *, quiet_return: bool = False
) -> tuple[int, ...]:
    """Select only source-authorized carries at this physical boundary."""
    if tick == 0:
        return (initial,)
    if tick == 1 and guarded is not None:
        return (guarded,)
    return (1,) if tick == 3 and quiet_return else (0, 1)


def issued_quiet_return(candidate: CertifiedBorderGrowth | None) -> bool:
    """Recognize the checked quiet-window premise on an issued six-cell tile.

    The caller must authenticate the candidate against the same owner and
    source and check the subsequent physical birth before using the result.
    """
    if candidate is None or candidate.growth_word != (1, 0):
        return False
    if len(candidate.window_tiles) != 3:
        return False
    tile = candidate.window_tiles[1]
    if tile is None or tile.k != 6:
        return False
    high, low = tile.high, tile.low
    sums: list[int] = []
    for power in (100000, 10000, 1000, 100, 10, 1):
        sums.append(high // power % 10 + low % 10)
        low //= 10
    return sums == [8, 10, 4, 4, 4, 4]


def retained_quiet_return(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    *,
    max_states: int,
) -> bool:
    """Reuse a complete six-cell receipt only under the current budget."""
    prior = owner.issuance_registry.lookup_border(source, 2, 6)
    if prior is None:
        return False
    prior.validate(owner, source)
    budget = max(
        prior.max_visited_states, prior.source_pair_inspections, prior.aperture_budget
    )
    return budget <= max_states and issued_quiet_return(prior)


def quiet_return_ready(bits: list[int], outer: list[tuple[int, int] | None]) -> bool:
    """Require the physical quiet/birth and the theorem's outer pair."""
    if bits != [1, 0, 1]:
        return False
    pair = outer[2]
    return pair is not None and sum(pair) == 17


def forced_outer_pair(
    tiles: set[tuple[int, int]], width: int
) -> tuple[int, int] | None:
    """Read the outer physical pair only when every admitted tile agrees."""
    choices = {(high // (10 ** (width - 1)), low % 10) for high, low in tiles}
    return next(iter(choices)) if len(choices) == 1 else None
