"""Charged frontier scratch for the source-owned Q19 border relation."""

from __future__ import annotations

from collections.abc import Callable, Generator
from contextlib import contextmanager
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


@contextmanager
def border_width_scratch(
    owner: ReversePairQ19OutputOwner,
) -> Generator[Callable[[int, int], None], None, None]:
    """Dynamically reserve the live graph frontier on its owner ledger."""
    entries = nodes = 0

    def adjust(entry_delta: int, node_delta: int) -> None:
        nonlocal entries, nodes
        if entry_delta >= 0 and node_delta >= 0:
            owner.ledger.reserve(
                owner.scratch_owner, entries=entry_delta, nodes=node_delta
            )
            entries += entry_delta
            nodes += node_delta
            return
        if entry_delta > 0 or node_delta > 0:
            raise ValueError("scratch reservation deltas must share a sign")
        release_entries, release_nodes = -entry_delta, -node_delta
        if release_entries > entries or release_nodes > nodes:
            raise RuntimeError("width scratch release exceeds its reservation")
        owner.ledger.release(
            owner.scratch_owner,
            entries=release_entries,
            nodes=release_nodes,
        )
        entries -= release_entries
        nodes -= release_nodes

    try:
        yield adjust
    finally:
        if entries or nodes:
            owner.ledger.release(owner.scratch_owner, entries=entries, nodes=nodes)
