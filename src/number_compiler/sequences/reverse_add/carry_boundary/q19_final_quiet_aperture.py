"""Bounded source-owned physical aperture for an unresolved final quiet port."""

from __future__ import annotations

from contextlib import ExitStack
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import (
    checked_decimal_edges,
    decimal_edge_kernel,
    decimal_edge_platform_supported,
)
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


def fill_final_quiet(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    bits: list[int],
    remaining: int,
    traces: tuple[list[tuple[int, int] | None], list[BorderTile | None]],
) -> tuple[int, int]:
    """Read one final physical pair; refuse unless the full source is admitted.

    This bounded, opt-in fallback executes and charges four physical edge steps.
    It grants no period, complete endpoint, or recurrence-skipping authority.
    """
    if not decimal_edge_platform_supported():
        return 0, 0
    outer_trace, window_trace = traces
    start = len(outer_trace) - 4
    word = tuple(bits)
    initial = source is owner.initial
    if initial and word == (1, 0, 1, 0):
        width = len(owner.initial_digits)
        emitted = False
    elif initial and len(word) == 5 and word[1:] == (1, 0, 1, 0):
        width = source.output_width
        emitted = True
        if width != len(owner.initial_digits) + word[0]:
            raise ValueError("Q19 emitted source width changed")
    elif not initial and word == (1, 0, 1, 0):
        width = source.output_width
        emitted = True
    else:
        return 0, 0
    if width < 8 or width > 128 or width & 1:
        return 0, 0
    depth = width // 2
    required = 5 * width + 4
    if required > remaining:
        return 0, 0
    kernel = decimal_edge_kernel()
    if kernel is None:
        return 0, 0
    owner.validate_issued_occurrence(source)
    with ExitStack() as stack:
        try:
            stack.enter_context(
                owner.ledger.reservation(
                    owner.scratch_owner, entries=8, nodes=8 * width + 64
                )
            )
        except BlockContextBudgetExceeded:
            return 0, 0
        if emitted:
            high = bytes(owner.digit(source, width - 1 - i) for i in range(depth))
            low = bytes(owner.digit(source, i) for i in range(depth))
        else:
            digits = owner.initial_digits
            high = bytes(reversed(digits[-depth:]))
            low = bytes(digits[:depth])
        owner.ledger.bump(keys.REVERSE_Q19_EDGE_SOURCE_READS, width)
        owner.ledger.bump(
            keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS, depth
        )
        pairs: list[tuple[int, int]] = []
        tiles: list[BorderTile] = []
        for growth in (1, 0, 1, 0):
            owner.ledger.bump(keys.REVERSE_Q19_EDGE_NATIVE_CALLS)
            response = kernel(high, low, width, 1, 1, width + 1)
            result = checked_decimal_edges(
                response,
                extent=len(high),
                width_limit=width + 1,
                cell_limit=2 * len(high) + 1,
            )
            owner.ledger.bump(keys.REVERSE_Q19_EDGE_CELLS, response[3])
            if result is None:
                return depth, 0
            high, low, next_width = result
            if next_width != width + growth:
                raise ValueError("Q19 aperture disagrees with certified width")
            width = next_width
            if min(len(high), len(low)) < 2:
                return depth, 0
            pairs.append((high[0], low[0]))
            tiles.append(BorderTile(2, 10 * high[0] + high[1], low[0] + 10 * low[1]))
        owner.validate_issued_occurrence(source)
        for index, (pair, tile) in enumerate(zip(pairs, tiles, strict=True), start):
            if outer_trace[index] is not None and outer_trace[index] != pair:
                raise ValueError("Q19 aperture disagrees with the source border")
            if window_trace[index] is not None and window_trace[index] != tile:
                raise ValueError("Q19 aperture disagrees with the source tile")
        for index, (pair, tile) in enumerate(zip(pairs, tiles, strict=True), start):
            outer_trace[index] = pair
            window_trace[index] = tile
        return depth, required
