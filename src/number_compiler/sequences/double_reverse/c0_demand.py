"""Shared demand and work limit for physical C0 aperture owners."""

from __future__ import annotations

from dataclasses import dataclass, fields
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import double_reverse as _keys

if TYPE_CHECKING:
    from number_compiler.resources.ledger import ResourceLedger

C0_CELL_CAP = 8 * 1024 * 1024


@dataclass(frozen=True, slots=True)
class C0PointedDemand:
    """A physical point and its receiving policy, distinct from action IDs."""

    seed: int
    generation: int
    position: int
    max_steps: int
    max_state_bits: int

    def exact(self) -> bool:
        return type(self) is C0PointedDemand and all(
            type(getattr(self, field.name)) is int for field in fields(self)
        )


def charge_transfers(
    ledger: ResourceLedger, edges: int, pairs: int, cells: int
) -> None:
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_EDGES, edges)
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_PAIRS, pairs)
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_CELLS, cells)
