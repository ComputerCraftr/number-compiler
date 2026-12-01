"""Exact Q19 source carry and reset acquisition from admitted pair intervals."""

from __future__ import annotations

from itertools import chain
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import reverse_add as _reverse_add_keys

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.carry_boundary.q19_word_summary import (
        Q19Summary,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


class BoundaryControlNotAuthorized(ValueError):
    """The finite boundary relation cannot certify every requested event."""


def initial_pair_interval(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    start: int,
    end: int,
) -> Q19Summary:
    """Fold an exact pair interval in source order without lowering the SLP."""
    width = source.pair_width
    half = owner.published_word_summary(source.root).symbols
    if not 0 <= start <= end <= width:
        raise IndexError((start, end))
    if end <= half:
        return owner.range_summary(source.root, start, end)
    if start >= half:
        return owner.range_summary(
            source.root, width - end, width - start, reverse=True
        )
    return owner.range_summary(source.root, start, half).then(
        owner.range_summary(source.root, width - end, width - half, reverse=True)
    )


def source_inner_carry(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    *,
    width: int,
    k: int,
    max_states: int,
) -> tuple[int, int]:
    """Authorize the first high-window carry from the actual Q19 pair source."""
    from number_compiler.sequences.reverse_add.carry_boundary.q19_conditional_stencil import (
        GuardedPairStencil,
    )

    stencil = GuardedPairStencil.from_occurrence(owner, source)
    if source is owner.initial:
        end = width - k
        complete = initial_pair_interval(owner, source, 0, end)
        if complete.domain == 0:
            depth = end
            carry = 0
        else:
            low, high = 1, end
            while low < high:
                middle = (low + high) // 2
                interval = initial_pair_interval(owner, source, end - middle, end)
                if interval.domain == 0:
                    low = middle + 1
                else:
                    high = middle
            depth = low
            decisive = initial_pair_interval(owner, source, end - depth, end)
            carry = int(decisive.domain == 1)
        owner.ledger.bump(
            _reverse_add_keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS,
            min(depth, max_states),
        )
        if depth > max_states:
            raise BoundaryControlNotAuthorized(
                "unresolved source 9-wire exceeds the reset probe budget"
            )
        if carry != stencil.carry_at(owner, end):
            raise AssertionError(
                "compressed source reset fold disagrees with Q19 carry"
            )
        return carry, depth

    half = (width + 1) // 2
    inspections = 0
    candidate_indices = chain(range(k, half), range(half - 1 - (width & 1), -1, -1))
    for index in candidate_indices:
        if inspections >= max_states:
            raise BoundaryControlNotAuthorized(
                "unresolved emitted-source 9-wire exceeds the reset probe budget"
            )
        inspections += 1
        owner.ledger.bump(
            _reverse_add_keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS
        )
        if stencil.source_growth and 0 < index < stencil.source_width:
            domain = stencil.next_carry_domain_at(owner, index)
        else:
            coefficient = stencil.cell_at(owner, index).coefficient
            domain = None if coefficient == 9 else int(coefficient > 9)
        if domain is not None:
            return domain, inspections
    return 0, inspections
