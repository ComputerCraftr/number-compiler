"""Budgeted temporary storage for exact temporal cone construction."""

from __future__ import annotations

from collections.abc import Callable
from typing import Literal

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.owned_memo import LedgerReservation


class TemporalSquareScratchCapacityRefused(BlockContextBudgetExceeded):
    """The bounded semantic compiler refused its temporary scratch budget."""


class TemporalSquarePublicationFailed(BlockContextBudgetExceeded):
    """A completed semantic cone could not be published into the SLP arena."""


def release_charged_container(
    scratch: TemporalSquareScratchReservation,
    clear: Callable[[], None],
    retained: int,
) -> None:
    """Clear one charged temporary container and return its live count."""
    if retained:
        try:
            scratch.release(retained, retained)
        finally:
            clear()


class TemporalSquareScratchReservation:
    """Batch ledger reservations while tracking exact live scratch use."""

    __slots__ = (
        "_growth_chunk",
        "_on_work",
        "_held_entries",
        "_held_nodes",
        "_live_entries",
        "_live_nodes",
        "_reservation",
    )

    def __init__(
        self,
        reservation: LedgerReservation,
        *,
        on_work: Callable[[int], None] | None = None,
    ) -> None:
        self._on_work = on_work
        self._reservation = reservation
        self._growth_chunk = 64
        self._held_entries = 0
        self._held_nodes = 0
        self._live_entries = 0
        self._live_nodes = 0

    def acquire(self, entries: int = 1, nodes: int = 1) -> None:
        if (
            type(entries) is not int
            or entries < 0
            or type(nodes) is not int
            or nodes < 0
        ):
            raise ValueError("scratch reservation increments must be nonnegative")
        if self._on_work is not None:
            self._on_work(max(entries, nodes, 1))
        next_entries = self._live_entries + entries
        next_nodes = self._live_nodes + nodes
        if next_entries <= self._held_entries and next_nodes <= self._held_nodes:
            # Reuse previously reserved chunk capacity.
            self._live_entries = next_entries
            self._live_nodes = next_nodes
            return
        missing_entries = max(0, next_entries - self._held_entries)
        missing_nodes = max(0, next_nodes - self._held_nodes)
        if missing_entries or missing_nodes:
            extra_entries = max(
                missing_entries,
                self._growth_chunk if missing_entries else 0,
            )
            extra_nodes = max(
                missing_nodes,
                self._growth_chunk if missing_nodes else 0,
            )
            try:
                self._reservation.reserve(
                    entries=extra_entries,
                    nodes=extra_nodes,
                )
            except BlockContextBudgetExceeded:
                try:
                    self._reservation.reserve(
                        entries=missing_entries,
                        nodes=missing_nodes,
                    )
                except BlockContextBudgetExceeded as exact_error:
                    raise TemporalSquareScratchCapacityRefused(
                        str(exact_error)
                    ) from exact_error
                self._held_entries += missing_entries
                self._held_nodes += missing_nodes
            else:
                self._held_entries += extra_entries
                self._held_nodes += extra_nodes
        self._live_entries = next_entries
        self._live_nodes = next_nodes

    def try_acquire(self, entries: int, nodes: int) -> bool:
        """Reserve before optional construction, or leave the workspace intact."""
        try:
            self.acquire(entries, nodes)
        except TemporalSquareScratchCapacityRefused:
            return False
        return True

    def release(self, entries: int = 1, nodes: int = 1) -> None:
        if (
            entries < 0
            or nodes < 0
            or entries > self._live_entries
            or nodes > self._live_nodes
        ):
            raise ValueError("scratch release exceeds live temporary storage")
        self._live_entries -= entries
        self._live_nodes -= nodes

    def release_unused_capacity(self) -> None:
        """Return chunk slack before retained SLP output competes for budget."""
        unused_entries = self._held_entries - self._live_entries
        unused_nodes = self._held_nodes - self._live_nodes
        if unused_entries or unused_nodes:
            self._reservation.release(entries=unused_entries, nodes=unused_nodes)
            self._held_entries = self._live_entries
            self._held_nodes = self._live_nodes

    def use_exact_growth(self) -> None:
        """Stop over-reserving while publishing output nodes to the SLP arena."""
        self.release_unused_capacity()
        self._growth_chunk = 1

    def __enter__(self) -> TemporalSquareScratchReservation:
        self._reservation.__enter__()
        return self

    def __exit__(
        self,
        exc_type: object,
        exc_value: object,
        traceback: object,
    ) -> Literal[False]:
        self._reservation.__exit__(exc_type, exc_value, traceback)
        return False
