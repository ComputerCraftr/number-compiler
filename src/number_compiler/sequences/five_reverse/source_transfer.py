"""Bounded transfer of a five-reversal owner's ordered physical ports."""

from __future__ import annotations

from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer

from .ports import (
    MAX_FIVE_REVERSE_MATRIX_STEPS,
    MAX_FIVE_REVERSE_TRACE_STEPS,
    FiveSourceTransfer,
)

if TYPE_CHECKING:
    from .term import FiveReverseTerm


def _transfer_source(
    owner: FiveReverseTerm, steps: int, *, trace: bool, target: list[int] | None = None
) -> FiveSourceTransfer:
    """Use the owner's one bounded transfer, optionally capturing its exact target."""
    steps = require_integer(
        steps, "physical transfer ticks", 0, MAX_FIVE_REVERSE_MATRIX_STEPS
    )
    if owner.generation + steps > owner.max_steps:
        raise BlockContextBudgetExceeded(
            "five-reversal transfer exceeds the remaining step budget"
        )
    if type(trace) is not bool:
        raise TypeError("source-transfer trace demand must be Boolean")
    if trace and steps > MAX_FIVE_REVERSE_TRACE_STEPS:
        raise ValueError("five-reversal trace exceeds 128 physical ticks")
    if target is not None and not trace:
        raise ValueError("exact target capture requires the physical trace")
    # A terminal-only demand retains two ports, not one source row per
    # tick. Reserve occurrence-sized history only for an explicit trace.
    entries = 1 + (steps if trace else 0)
    nodes = 4 + (5 * steps if trace else 0)
    with owner._lock:
        owner.check_open()
        with owner.resource_ledger.reservation(
            owner._scratch_owner, entries=entries, nodes=nodes
        ):
            return owner._source_transfer_reserved(steps, trace, target)


class FiveSourceTransferMixin:
    """Expose the existing bounded transfer on a live family source."""

    __slots__ = ()

    def source_transfer(self, steps: int, *, trace: bool = False) -> FiveSourceTransfer:
        """Publish an exact finite port relation from this term's endpoint."""
        return _transfer_source(cast("FiveReverseTerm", self), steps, trace=trace)
