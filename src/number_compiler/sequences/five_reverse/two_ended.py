"""Bounded source-owned physical edge checkpoints for five-reversal."""

from __future__ import annotations

from contextlib import ExitStack
from dataclasses import dataclass
from itertools import chain
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.kernels import (
    DecimalEdgeKernel,
    checked_decimal_edges,
    reflected_decimal_edge_kernel,
)
from number_compiler.resources.ledger import OwnedMemo
from number_compiler.resources.metric_keys import five_reverse as keys
from number_compiler.resources.payload_contracts import (
    PayloadAuditContribution,
    PayloadAuditEntry,
    PayloadAuditStoreBinding,
)

from .ports import FiveBorderPort, FiveSourceTransfer, source_residue45

if TYPE_CHECKING:
    from number_compiler.resources.ledger import ResourceLedger

    from .source_adapter import FiveReverseSource


@dataclass(frozen=True, slots=True)
class FiveEdgeCheckpoint:
    source: FiveReverseSource
    start: int
    at: int
    initial: FiveBorderPort
    high: bytes
    low: bytes
    width: int


def _cost(_key: int, value: FiveEdgeCheckpoint) -> int:
    return 24 + (len(value.high) + len(value.low) + 7) // 8


def _snapshot(value: FiveEdgeCheckpoint) -> tuple[object, ...]:
    port = value.initial
    return (
        value.source,
        value.source.issuer,
        value.source.seed,
        value.start,
        value.at,
        port.decimal_width,
        port.high_digits,
        port.low_digits,
        port.residue45,
        value.high,
        value.low,
        value.width,
    )


def _audit_edges(ledger: object, root: object) -> PayloadAuditContribution:
    if type(root) is not FiveEdgeOwner or ledger is not root.ledger:
        raise ValueError("foreign five-reversal edge owner")
    return root.audit_payloads(ledger)


def _port(
    seed: int, generation: int, high: bytes, low: bytes, width: int
) -> FiveBorderPort:
    low_value = low[0] + 10 * low[1] + 100 * low[2]
    return FiveBorderPort(
        width,
        tuple(high[:3]),
        digits_lsd(low_value, 10),
        source_residue45(seed, generation),
    )


def _checked_edges(
    value: tuple[bytes | None, bytes | None, int, int],
    max_width: int,
    max_cells: int,
    extent: int,
) -> tuple[bytes, bytes, int, int] | None:
    checked = checked_decimal_edges(
        value, extent=extent, width_limit=max_width, cell_limit=max_cells
    )
    if checked is None:
        return None
    high, low, width = checked
    if len(high) < 3:
        raise ValueError("five-reversal edge kernel changed its admitted geometry")
    return high, low, width, value[3]


class FiveEdgeOwner:
    """Retain one completed edge checkpoint under its exact source owner."""

    def __init__(
        self,
        source: FiveReverseSource,
        ledger: ResourceLedger,
        generation: int,
        max_steps: int,
        max_state_bits: int,
        scratch_owner: int,
    ) -> None:
        self.source = source
        self.ledger = ledger
        self.binding = (source, generation, max_steps, max_state_bits, scratch_owner)
        owner = ledger.register("five-reversal-two-ended", "observation-cache")
        self._states: OwnedMemo[int, FiveEdgeCheckpoint] = OwnedMemo(
            ledger, owner, node_cost=_cost
        )
        self._issued: tuple[object, ...] | None = None
        self._audit_states = self._states.audit_snapshot().container
        ledger.register_execution_root(self)
        ledger.register_payload_audit_contract(
            self,
            "five_reverse",
            (
                PayloadAuditStoreBinding(
                    owner, "_audit_states", "observation-cache", ("source",)
                ),
            ),
            _audit_edges,
        )

    def audit_payloads(self, ledger: object) -> PayloadAuditContribution:
        memo = self._states
        account = self.ledger.account_status(memo.owner)
        if (
            memo.ledger is not ledger
            or memo.audit_snapshot().container is not self._audit_states
            or account.container_identity != id(self._audit_states)
            or account.disposed
            or memo.node_cost is not _cost
            or memo.audit_snapshot().dynamic_nodes != account.nodes
            or account.entries != len(memo)
        ):
            raise ValueError("invalid five-reversal edge ledger binding")
        approved: list[PayloadAuditEntry] = []
        invalid: list[PayloadAuditEntry] = []
        for key, value in memo.items():
            valid = (
                key == 0
                and type(value) is FiveEdgeCheckpoint
                and value.source is self.source
                and _snapshot(value) == self._issued
                and value.start == self.binding[1]
                and value.start <= value.at <= self.binding[2]
                and _checked_edges(
                    (value.high, value.low, value.width, 0),
                    value.width,
                    0,
                    len(value.high),
                )
                is not None
            )
            destination = approved if valid else invalid
            destination.extend(
                (
                    PayloadAuditEntry(memo.owner, key),
                    PayloadAuditEntry(memo.owner, value),
                )
            )
        return PayloadAuditContribution(tuple(approved), tuple(invalid))

    def dispose(self) -> None:
        self.ledger.remove_payload_audit_contract(self, "five_reverse")
        self._states.dispose()
        self._issued = None

    def initial_digit(
        self,
        source: FiveReverseSource,
        generation: int,
        max_steps: int,
        max_state_bits: int,
        scratch_owner: int,
        position: int,
    ) -> int | None:
        """Project the already-issued initial border without opening its source."""
        if source is not self.source or self.binding != (
            source,
            generation,
            max_steps,
            max_state_bits,
            scratch_owner,
        ):
            raise ValueError("five-reversal edge checkpoint guard changed")
        retained = self._states.get(0)
        if retained is None:
            return None
        if (
            type(retained) is not FiveEdgeCheckpoint
            or retained.source is not source
            or retained.start != generation
            or _snapshot(retained) != self._issued
        ):
            raise ValueError("five-reversal edge checkpoint is stale or foreign")
        port = retained.initial
        if position >= port.decimal_width:
            result = 0
        elif position < 3:
            result = port.low_digits[position] if position < len(port.low_digits) else 0
        elif (from_high := port.decimal_width - 1 - position) < 3:
            result = port.high_digits[from_high]
        else:
            return None
        self.ledger.bump(keys.FIVE_REVERSE_TWO_END_DIGIT_HITS)
        return result

    def transfer(
        self,
        source: FiveReverseSource,
        generation: int,
        steps: int,
        max_steps: int,
        max_state_bits: int,
        scratch_owner: int,
    ) -> FiveSourceTransfer | None:
        if source is not self.source:
            raise ValueError("five-reversal edges belong to a different source")
        if self.binding != (
            source,
            generation,
            max_steps,
            max_state_bits,
            scratch_owner,
        ):
            raise ValueError("five-reversal edge checkpoint guard changed")
        if generation + steps > max_steps:
            raise BlockContextBudgetExceeded(
                "five-reversal transfer exceeds its step budget"
            )
        if (
            generation < 32
            or generation + steps > 1024
            or source.seed.bit_length() < 2048
        ):
            return None
        kernel = reflected_decimal_edge_kernel()
        if kernel is None:
            return None
        retained = self._states.get(0)
        target = generation + steps
        if retained is not None and (
            type(retained) is not FiveEdgeCheckpoint
            or retained.source is not source
            or _snapshot(retained) != self._issued
            or retained.start != generation
            or retained.at < generation
            or retained.at > max_steps
            or retained.width < 2 * len(retained.high)
            or len(retained.high) != len(retained.low)
            or len(retained.high) < 3
            or retained.high[0] == 0
            or any(value > 9 for value in chain(retained.high, retained.low))
            or retained.initial.residue45 != source_residue45(source.seed, generation)
        ):
            raise ValueError("five-reversal edge checkpoint is stale or foreign")
        if retained is not None and retained.at <= target:
            extra = target - retained.at
            if len(retained.high) >= 3 + 2 * extra:
                if extra == 0:
                    self.ledger.bump(keys.FIVE_REVERSE_TWO_END_REUSES)
                    return self._packet(
                        source.seed,
                        generation,
                        steps,
                        retained.initial,
                        _port(
                            source.seed,
                            target,
                            retained.high,
                            retained.low,
                            retained.width,
                        ),
                    )
                return self._advance_existing(
                    kernel, retained, target, max_state_bits, scratch_owner
                )
        return self._acquire(
            kernel, source, generation, steps, max_state_bits, scratch_owner
        )

    def _packet(
        self,
        seed: int,
        generation: int,
        steps: int,
        initial: FiveBorderPort,
        terminal: FiveBorderPort,
    ) -> FiveSourceTransfer:
        self.ledger.bump(keys.FIVE_REVERSE_SOURCE_TRANSFER_TICKS, steps)
        return FiveSourceTransfer(
            generation,
            steps,
            source_residue45(seed, generation),
            source_residue45(seed, generation + steps),
            initial,
            terminal,
            (),
        )

    def _advance_existing(
        self,
        kernel: DecimalEdgeKernel,
        retained: FiveEdgeCheckpoint,
        target: int,
        max_state_bits: int,
        scratch_owner: int,
    ) -> FiveSourceTransfer | None:
        extra = target - retained.at
        if (10 ** (retained.width + extra) - 1).bit_length() > max_state_bits:
            return None
        amount = 4 * len(retained.high) + 128
        with ExitStack() as scope:
            try:
                scope.enter_context(
                    self.ledger.reservation(scratch_owner, entries=amount, nodes=amount)
                )
            except BlockContextBudgetExceeded:
                return None
            response = kernel(
                retained.high,
                retained.low,
                retained.width,
                extra,
                5,
                retained.width + extra,
            )
            result = _checked_edges(
                response,
                retained.width + extra,
                2 * len(retained.high) * extra,
                len(retained.high),
            )
            self.ledger.bump(keys.FIVE_REVERSE_TWO_END_CELLS, response[3])
            if result is None:
                return None
            high, low, width, _ = result
            self.ledger.bump(keys.FIVE_REVERSE_TWO_END_REUSES)
            updated = FiveEdgeCheckpoint(
                retained.source,
                retained.start,
                target,
                retained.initial,
                high,
                low,
                width,
            )
            self._publish(updated)
            return self._packet(
                retained.source.seed,
                retained.start,
                target - retained.start,
                retained.initial,
                _port(retained.source.seed, target, high, low, width),
            )

    def _publish(self, value: FiveEdgeCheckpoint) -> None:
        previous = self._states.get(0)
        if previous is not None and previous.at > value.at:
            return
        try:
            self._states[0] = value
        except BlockContextBudgetExceeded:
            return
        self._issued = _snapshot(value)
        self.ledger.bump(keys.FIVE_REVERSE_TWO_END_PUBLICATIONS)

    def _acquire(
        self,
        kernel: DecimalEdgeKernel,
        source: FiveReverseSource,
        generation: int,
        steps: int,
        max_state_bits: int,
        scratch_owner: int,
    ) -> FiveSourceTransfer | None:
        target = generation + steps
        width_bound = (source.seed.bit_length() * 30103 + 99999) // 100000
        halo = 3 + 2 * target
        amount = 4 * width_bound + 12 * halo + 512
        with ExitStack() as scope:
            try:
                scope.enter_context(
                    self.ledger.reservation(scratch_owner, entries=amount, nodes=amount)
                )
            except BlockContextBudgetExceeded:
                return None
            try:
                word = str(source.seed)
            except ValueError:
                return None
            zeroes = len(word) - len(word.rstrip("0"))
            self.ledger.bump(
                keys.FIVE_REVERSE_TWO_END_SOURCE_DIGITS, len(word) + zeroes + 1
            )
            if zeroes:
                try:
                    scope.enter_context(
                        self.ledger.reservation(
                            scratch_owner, entries=12 * zeroes, nodes=12 * zeroes
                        )
                    )
                except BlockContextBudgetExceeded:
                    return None
            halo += zeroes
            if (
                len(word) < 2 * halo
                or (10 ** (len(word) + target) - 1).bit_length() > max_state_bits
            ):
                return None
            initial_high = bytes(int(d) for d in word[:halo])
            initial_low = bytes(int(d) for d in word[-halo:][::-1])
            self.ledger.bump(keys.FIVE_REVERSE_TWO_END_SOURCE_DIGITS, 2 * halo)
            response = kernel(
                initial_high, initial_low, len(word), generation, 5, len(word) + target
            )
            result = _checked_edges(
                response, len(word) + target, 2 * halo * generation, halo
            )
            self.ledger.bump(keys.FIVE_REVERSE_TWO_END_CELLS, response[3])
            if result is None:
                return None
            high, low, width, _ = result
            initial = _port(source.seed, generation, high, low, width)
            if steps:
                response = kernel(high, low, width, steps, 5, len(word) + target)
                result = _checked_edges(
                    response, len(word) + target, 2 * len(high) * steps, len(high)
                )
                self.ledger.bump(keys.FIVE_REVERSE_TWO_END_CELLS, response[3])
                if result is None:
                    return None
                high, low, width, _ = result
            terminal = _port(source.seed, target, high, low, width)
            self._publish(
                FiveEdgeCheckpoint(
                    source, generation, target, initial, high, low, width
                )
            )
            return self._packet(source.seed, generation, steps, initial, terminal)
