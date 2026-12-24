"""Bounded transfer of a five-reversal owner's ordered physical ports."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer

from .ports import (
    MAX_FIVE_REVERSE_MATRIX_STEPS,
    MAX_FIVE_REVERSE_TRACE_STEPS,
    FiveSourceTransfer,
)

if TYPE_CHECKING:
    from _thread import RLock

    from number_compiler.resources.ledger import ResourceLedger


class FiveSourceTransferMixin:
    """Expose bounded transfers from the live family source."""

    __slots__ = ()

    if TYPE_CHECKING:
        generation: int
        max_steps: int
        resource_ledger: ResourceLedger
        _lock: RLock
        _scratch_owner: int

        def check_open(self) -> None: ...

        def _source_transfer_reserved(
            self, steps: int, trace: bool, target: list[int] | None = None
        ) -> FiveSourceTransfer: ...

    def _bounded_transfer(
        self, steps: int, *, trace: bool, target: list[int] | None = None
    ) -> FiveSourceTransfer:
        steps = require_integer(
            steps, "physical transfer ticks", 0, MAX_FIVE_REVERSE_MATRIX_STEPS
        )
        if self.generation + steps > self.max_steps:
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
        with self._lock:
            self.check_open()
            with self.resource_ledger.reservation(
                self._scratch_owner, entries=entries, nodes=nodes
            ):
                return self._source_transfer_reserved(steps, trace, target)

    def source_transfer(self, steps: int, *, trace: bool = False) -> FiveSourceTransfer:
        """Publish an exact finite port relation from this term's endpoint."""
        return self._bounded_transfer(steps, trace=trace)

    def source_transfer_with_target(self) -> tuple[FiveSourceTransfer, int]:
        """Return this owner's exact two-tick trace and captured physical target."""
        target: list[int] = []
        transfer = self._bounded_transfer(2, trace=True, target=target)
        if len(target) != 1:
            raise ArithmeticError("prefix continuation lost its physical target")
        return transfer, target[0]
