"""Owned temporal action lookup, issuance, and publication rollback."""

from __future__ import annotations

from collections.abc import Generator
from contextlib import contextmanager
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import double_reverse as _double_reverse_keys
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    growth_ports,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_types import (
    DoubleReversePortAction,
    IssuedDoubleReversePortAction,
)

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )


def _issue_endpoint_action(
    self: DoubleReverseTemporalHashlife,
    root: int,
    target: int,
    steps: int,
    phase: int,
) -> DoubleReversePortAction:
    """Seal a guarded endpoint under its complete source action key."""
    left, right = growth_ports(phase, steps)
    action = DoubleReversePortAction(
        self.scoped_handle(root),
        self.scoped_handle(target),
        steps,
        phase,
        (phase + 2 * steps) % 4,
        left,
        right,
    )
    self._refresh_node_memos()
    self._issue_action((root, steps, phase), action)
    self.ledger.bump(
        _double_reverse_keys.DOUBLE_REVERSE_TEMPORAL_PORT_ACTION_PUBLICATIONS
    )
    return action


@contextmanager
def endpoint_transaction(
    self: DoubleReverseTemporalHashlife,
) -> Generator[None, None, None]:
    """Keep issued actions and the source cursor provisional on failure."""
    outer = self._transaction_actions is None
    if outer:
        self._transaction_actions = []
    journal = self._transaction_actions
    assert journal is not None
    start = len(journal)
    prefix = self._prefix_issued
    binding = self._prefix_binding_snapshot
    checkpoint = len(self.arena.nodes)
    try:
        yield
    except BaseException:
        for key, previous, issued in reversed(journal[start:]):
            if self._actions.get(key) is issued:
                if previous is None:
                    del self._actions[key]
                else:
                    self._actions[key] = previous
        count = len(journal) - start
        del journal[start:]
        self.ledger.release(self.scratch_owner, entries=count, nodes=count)
        if prefix is None:
            if self._prefixes.get(self.source_root) is not None:
                del self._prefixes[self.source_root]
        else:
            self._prefixes[self.source_root] = prefix
        self._prefix_issued = prefix
        self._prefix_binding_snapshot = binding
        if len(self.arena.nodes) > checkpoint:
            self.arena.rollback_unpublished_suffix(checkpoint)
        raise
    finally:
        if outer:
            count = len(journal)
            self.ledger.release(self.scratch_owner, entries=count, nodes=count)
            self._transaction_actions = None


def _lookup_action(
    self: DoubleReverseTemporalHashlife, root: int, steps: int, phase: int
) -> DoubleReversePortAction | None:
    """Look up an issued whole-source action without executing a miss."""
    self._refresh_node_memos()
    issued = self._actions.get((root, steps, phase))
    if issued is None:
        return None
    if type(issued) is not IssuedDoubleReversePortAction:
        raise ValueError("temporal action memo payload is malformed")
    action = issued.action
    self._validate_issued_action(action, issued)
    if (
        action.source != self.scoped_handle(root)
        or action.steps != steps
        or action.phase_in != phase
    ):
        raise ValueError("cached 2rev10 action belongs to another source")
    self.ledger.bump(
        _double_reverse_keys.DOUBLE_REVERSE_TEMPORAL_PORT_ACTION_CACHE_HITS
    )
    return action
