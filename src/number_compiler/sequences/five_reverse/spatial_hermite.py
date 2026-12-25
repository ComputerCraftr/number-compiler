"""Explicit signed spatial observation over an admitted five-reversal front."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import require_integer

if TYPE_CHECKING:
    from _thread import RLock

    from .padded_train import FiveOrderedStageBand
    from .source_adapter import FiveReverseSource, FiveReverseSourceAdapter


class FiveSpatialHermiteMixin:
    """Demand a source-owned staircase band without acquiring a full endpoint."""

    __slots__ = ()

    if TYPE_CHECKING:
        _adapter: FiveReverseSourceAdapter
        _source: FiveReverseSource
        _scratch_owner: int
        _lock: RLock
        max_state_bits: int

    def read_spatial_hermite(self, start: int, count: int) -> tuple[int, int] | None:
        start = require_integer(start, "Hermite band start", 0)
        count = require_integer(count, "Hermite band count", 1, self.max_state_bits)
        with self._lock:
            return self._adapter.read_front_hermite(
                self._source, start, count, self._scratch_owner
            )

    def read_ordered_train_band(
        self, start: int, count: int
    ) -> FiveOrderedStageBand | None:
        """Observe source-issued ordered ports on a supported finite train band."""
        start = require_integer(start, "digit coordinate", 0)
        count = require_integer(count, "digit band width", 1, self.max_state_bits)
        with self._lock:
            return self._adapter.read_ordered_train_band(
                self._source, start, count, self._scratch_owner
            )
