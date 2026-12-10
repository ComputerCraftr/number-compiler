"""The source-issued first round and its exact requested cut."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.comma.source_descriptor_candidate import (
    Position,
    descriptor_decimal_cut,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    SignedSourceCut,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
    Charge,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle

INITIAL_SOURCE: Position = ("Near", 1, 0, 1)
# Every physical step adds at most 99. This bound keeps the query below
# the first width crossing even if every step takes the largest increment.
# Comma_CRT_N2_Checked_Writer authenticates the first fork's exact
# literal time from the cycle origin. The clock reader rechecks this.
INITIAL_STOP_OFFSET: int = 143_298_005_692
# The checked initial action owns the terminal value at the fork. The next
# one-based query is selected by the source-authenticated CRT action.
FIRST_POST_FORK_INDEX: int = ORIGIN_INDEX + INITIAL_STOP_OFFSET + 1
INITIAL_VALUE: int = 2 * 10**ORIGIN_EXPONENT - 1
INITIAL_SAFE_OFFSET: int = (10 ** (ORIGIN_EXPONENT + 1) - 1 - INITIAL_VALUE) // 99


def initial_source_cut(
    source: IndexedSourceCycle,
    index: int,
    work: Charge,
    bits: Charge,
    *,
    spatial: bool,
) -> DecimalSourceCut | None:
    """Issue an exact cut within the source's first authenticated round."""
    offset = index - ORIGIN_INDEX
    if not 0 <= offset <= INITIAL_STOP_OFFSET:
        return None
    if offset > INITIAL_SAFE_OFFSET:
        from number_compiler.sequences.comma.source_initial_clock import (
            read_initial_value,
        )

        try:
            return SignedSourceCut(0, 0, read_initial_value(source, index, work, bits))
        except BlockContextBudgetExceeded:
            # The temporary checked chart may not fit the caller's budget.
            return None
    source.require_active()
    recipe = source.initial_source_round((ORIGIN_EXPONENT, INITIAL_SOURCE), work)
    if recipe[0][0].source != INITIAL_SOURCE or recipe[0][-1].action != "Cross":
        raise PermissionError("initial source action has a foreign chart or boundary")
    _, cut = descriptor_decimal_cut(
        *recipe,
        ORIGIN_EXPONENT,
        offset,
        charge_work=work,
        charge_bits=bits,
        spatial=spatial,
    )
    source.require_active()
    return cut
