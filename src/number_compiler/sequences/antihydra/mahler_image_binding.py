"""Mahler source-image root binding, publication, and ledger lifecycle."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.hashlife.execution.dyadic_return_images import (
    DyadicReturnActionID,
    DyadicReturnImageID,
    DyadicReturnImageWorkspace,
    DyadicReturnSourceID,
)
from number_compiler.resources.metric_keys import antihydra as _antihydra_keys
from number_compiler.resources.stores import LedgerDict

if TYPE_CHECKING:
    from collections.abc import Hashable

    from number_compiler.hashlife.execution.source_image_inventory import (
        SourceImageCandidate,
        SourceImageView,
    )
    from number_compiler.sequences.antihydra.mahler_source_actions import (
        MahlerOccurrenceConsumer,
    )


class MahlerRootReceiptOwner(DyadicReturnImageWorkspace):
    """Own the optional authenticated companion to an arithmetic root image."""

    _mahler_consumer: MahlerOccurrenceConsumer | None

    def _initialize_mahler_bindings(self) -> None:
        self.mahler_bindings: (
            LedgerDict[
                tuple[DyadicReturnSourceID, DyadicReturnActionID],
                tuple[int, int, int | None],
            ]
            | None
        ) = None
        self._mahler_wire: tuple[int, int, int | None] | None = None
        self.mahler_binding_owner: int | None = None

    def _bind_mahler_root(
        self,
        consumer: MahlerOccurrenceConsumer,
        *,
        retain: bool,
    ) -> None:
        """Authenticate the published occurrence before optionally retaining it."""
        source = self.source_node(self.root_source)
        record = consumer.records.get((self.steps, source.residue))
        if record is None:
            raise ValueError("source-action construction lost its root occurrence")
        node, normal, _publisher = record
        summary = self.image_node(self.root_payload).summary
        if (node.transfer, node.delta, node.minimum, node.odd_steps) != (
            summary.transfer,
            summary.delta,
            summary.minimum,
            summary.odd_steps,
        ):
            raise ValueError("source-action occurrence has another admitted root image")
        consumer.count("source_action_active")
        if not retain:
            return
        owner = self.ledger.register(
            f"mahler-root-action-{self.image_owner}", "arithmetic_source_action"
        )
        self.mahler_binding_owner = owner
        bindings: LedgerDict[
            tuple[DyadicReturnSourceID, DyadicReturnActionID],
            tuple[int, int, int | None],
        ] = self.ledger.make_dict(owner, nodes_per_entry=3)
        self.mahler_bindings = bindings
        self.ledger.reserve(owner, entries=1, nodes=3)
        wire = normal.wire()
        bindings[(self.root_source, self.root_action)] = wire
        self._mahler_wire = wire

    def _dispose_mahler_bindings(self) -> None:
        owner = self.mahler_binding_owner
        if owner is None:
            return
        retained = self.ledger.inventory_owner(owner)
        if self.mahler_bindings is not None:
            self.mahler_bindings.clear()
        self.ledger.release(owner, entries=retained.entries, nodes=retained.nodes)
        self.ledger.mark_disposed(owner)
        self.mahler_bindings = None
        self.mahler_binding_owner = None
        self._mahler_wire = None

    def mahler_root_wire(
        self,
    ) -> tuple[int, int, int | None] | None:
        """Read and revalidate the companion of this admitted source/action."""
        if self.mahler_bindings is None:
            return None
        wire = self.mahler_bindings.get((self.root_source, self.root_action))
        if wire is not self._mahler_wire or type(wire) is not tuple or len(wire) != 3:
            raise ValueError("Mahler root lost its exact occurrence binding")
        extent, offset, cap = wire
        transfer = self.image_node(self.root_payload).summary.transfer
        self.ledger.bump(
            _antihydra_keys.MAHLER_HASHLIFE_ROOT_VALIDATION_OPERAND_BITS,
            transfer.upper.bit_length()
            + abs(transfer.offset).bit_length()
            + transfer.lower.bit_length(),
        )
        if (
            type(extent) is not int
            or type(offset) is not int
            or type(cap) is not int
            or extent != self.steps
            or offset != -12 * (transfer.upper + transfer.offset - transfer.lower)
            or cap != (6 if extent == 1 else 6 * transfer.upper + offset)
        ):
            raise ValueError("Mahler root lost its source-bound predicate")
        return wire

    @property
    def mahler_wire(
        self,
    ) -> tuple[int, int, int | None] | None:
        return self._mahler_wire

    def _publish_mahler_root_candidate(
        self,
        candidate: SourceImageCandidate,
        action: Hashable,
        source: SourceImageView,
    ) -> None:
        """Publish only the root result bound to this consumer and source."""
        consumer = self._mahler_consumer
        if (
            consumer is None
            or type(action) is not DyadicReturnActionID
            or action != self.root_action
            or source.binding.source != self.root_source
            or self.action_node(action).width != self.steps
        ):
            return
        payload = candidate.payload
        if type(payload) is not DyadicReturnImageID:
            raise TypeError("Mahler constructor returned another image sort")
        root_source = self.source_node(self.root_source)
        publisher = root_source.residue + (root_source.lift << root_source.precision)
        consumer.publish_root(self.image_node(payload).summary, publisher=publisher)
