"""Experimental wide finite chart with a bounded transient ledger owner.

Nodes below are logical cell/working-value units, not an allocator byte cap.
The caller still owns the input and the scalar output under its bit limit.
"""

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse.finite_h_runtime import (
    native_module,
    try_finite_prefix,
)

# Two 257-cell native buffers, five 257-cell input/output conversion units
# (including the reused 512-digit buffer), and four 257-unit integer
# workspaces. This is logical accounting, not a
# theorem about Python object headers, allocator size classes or total RSS.
WIDE_SCRATCH_NODES = 11 * 257
_WIDE_MAX_NODES = 4096


def try_wide_prefix(
    seed: int, radix: int, multiplier: int, index: int, max_bits: int, max_nodes: int
) -> tuple[int, int] | None:
    """Reserve before extraction; on reservation refusal retain the narrow path."""
    if seed == 0 or seed.bit_length() > 512:
        return None
    if max_nodes < WIDE_SCRATCH_NODES:
        return None
    # Do not import the ledger/arena graph for a pure wheel or an older native
    # wheel that does not supply this optional binding.
    if not callable(getattr(native_module(), "finite_even_h_wide_batch", None)):
        return None
    from number_compiler.resources.ledger import ResourceLedger

    ledger = ResourceLedger(max_nodes=min(max_nodes, _WIDE_MAX_NODES))
    owner = ledger.register("wide-even-h-scratch", "finite_chart_scratch")
    try:
        ledger.reserve(owner, nodes=WIDE_SCRATCH_NODES)
    except BudgetExhausted:
        return None
    try:
        return try_finite_prefix(
            seed,
            radix,
            multiplier,
            index,
            max_bits,
            max_cells=256,
            scratch_ledger=ledger,
            scratch_owner=owner,
        )
    finally:
        ledger.release(owner, nodes=WIDE_SCRATCH_NODES)
