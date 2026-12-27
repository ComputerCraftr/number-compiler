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

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        SelectedWidth,
        WidthChannel,
    )
    from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
    from number_compiler.resources.ledger import ResourceLedger

    from .prefix_guard import PrefixGuardResult
    from .source_adapter import FiveReverseSourceAdapter
    from .wake_cone_return import FiveWakeConeComparison
    from .wake_reblocking import FiveWakeReblockedTail


class FiveSourceTransferMixin:
    """Expose bounded transfers from the live family source."""

    __slots__ = ()

    if TYPE_CHECKING:
        generation: int
        max_steps: int
        resource_ledger: ResourceLedger
        _lock: RLock
        _scratch_owner: int
        _adapter: FiveReverseSourceAdapter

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

    def checked_wake_cone_comparison(
        self, *, horizon_pairs: int, max_work: int
    ) -> FiveWakeConeComparison | None:
        """Issue a finite ordered source/return halo comparison."""
        from .wake_cone_return import compare_issued_wake_cone

        with self._lock:
            return compare_issued_wake_cone(
                self._adapter, self._scratch_owner, horizon_pairs, max_work
            )

    def selected_wake_cone_pair_width(
        self,
        receipt: FiveWakeConeComparison,
        demand: LucasPhaseDemand,
        channel: WidthChannel,
        *,
        max_work: int,
    ) -> SelectedWidth:
        """Read source-authenticated complete-pair width changes."""
        from .wake_cone_return import select_wake_cone_pair_width

        with self._lock:
            return select_wake_cone_pair_width(
                self._adapter, self._scratch_owner, receipt, demand, channel, max_work
            )

    def checked_wake_reblocked_tail(
        self, *, max_work: int
    ) -> FiveWakeReblockedTail | None:
        """Check the finite returned wake edge against this live physical source."""
        from .wake_reblocking import issue_wake_reblocked_tail

        with self._lock:
            return issue_wake_reblocked_tail(
                self._adapter, self._scratch_owner, max_work
            )

    def read_wake_reissued_clearance(
        self, receipt: FiveWakeReblockedTail, *, count: int, max_work: int
    ) -> tuple[int, ...] | None:
        """Consume an authenticated reblocked tail for its finite clear prefix."""
        from .padded_edge import (
            FIVE_PADDED_EDGE,
            FIVE_PADDED_EDGE_PHASES,
            FIVE_PADDED_WAKE,
        )
        from .wake_reblocking import FiveWakeReblockedTail, issue_wake_reblocked_tail

        if type(receipt) is not FiveWakeReblockedTail:
            raise TypeError("wake clearance needs its source-issued reblocked tail")
        count = require_integer(count, "wake clearance digit count", 1)
        with self._lock:
            owner = self._adapter.term
            receipt.require_owner(owner)
            current = issue_wake_reblocked_tail(
                self._adapter, self._scratch_owner, max_work
            )
            if current is None:
                return None
            if receipt.binding() != current.binding():
                raise ValueError("wake reblocked tail no longer matches its source")
            if count > current.remaining_clearance:
                return None
            source = self._adapter.source
            wake = self._adapter.cached_wake(source, self._scratch_owner)
            if wake is None:
                return None
            pairs = current.ticks // 2
            cycles = pairs // len(FIVE_PADDED_EDGE_PHASES)
            start = len(FIVE_PADDED_EDGE) + cycles * len(FIVE_PADDED_WAKE)
            return wake.read(
                start, count, pairs, self.resource_ledger, self._scratch_owner
            )

    def selected_wake_reissued_pair_width(
        self, receipt: FiveWakeReblockedTail, *, horizon_pairs: int, max_work: int
    ) -> PrefixGuardResult | None:
        """Select the next pair's width under a finite authenticated halo."""
        from .wake_reblocking import selected_reissued_wake_pair_width

        with self._lock:
            return selected_reissued_wake_pair_width(
                self._adapter, self._scratch_owner, receipt, horizon_pairs, max_work
            )

    def selected_wake_reissued_two_pair_effect(
        self, receipt: FiveWakeReblockedTail, *, horizon_pairs: int, max_work: int
    ) -> PrefixSafety | None:
        """Compose the next two physical pair-width effects under the wake guard."""
        from .wake_reblocking import selected_reissued_wake_two_pair_effect

        with self._lock:
            return selected_reissued_wake_two_pair_effect(
                self._adapter, self._scratch_owner, receipt, horizon_pairs, max_work
            )

    def selected_wake_reissued_width_events(
        self,
        receipt: FiveWakeReblockedTail,
        demand: LucasPhaseDemand,
        channel: WidthChannel,
        *,
        horizon_pairs: int,
        max_work: int,
    ) -> SelectedWidth:
        """Select supported chronological width events from this live source."""
        from .wake_reblocking import selected_reissued_wake_width_events

        with self._lock:
            return selected_reissued_wake_width_events(
                self._adapter,
                self._scratch_owner,
                receipt,
                demand,
                channel,
                horizon_pairs,
                max_work,
            )
