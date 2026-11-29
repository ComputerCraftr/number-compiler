"""Fixed execution-family interface consumed by the shared tile scheduler."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, Protocol, TypeGuard

from number_compiler.arithmetic.contracts.block_effect import BlockEffect, _effect_key
from number_compiler.arithmetic.contracts.input_validation import is_runtime_instance
from number_compiler.hashlife.tiles.ordered_boolean_support import (
    OrderedBooleanSupport,
    OrderedBooleanSupportArena,
)
from number_compiler.hashlife.tiles.temporal_cocycle import TemporalCocycle

if TYPE_CHECKING:
    from number_compiler.arithmetic.functions.finite_function_types import (
        AtomSort,
        FinitePort,
    )
    from number_compiler.hashlife.actions.field_actions import FieldCellActionID
    from number_compiler.hashlife.execution.tile_causal import CausalTileEngine
    from number_compiler.hashlife.execution.tile_kernel import (
        PrimitiveTileKernelAdapter,
    )
    from number_compiler.hashlife.execution.tile_scheduler import TileScheduler
    from number_compiler.hashlife.interfaces.diamond_kernel import PrimitiveKernel
    from number_compiler.hashlife.interfaces.semantic_bits import FactoredFunctionID
    from number_compiler.hashlife.interfaces.semantic_structures import LocalInterfaceID
    from number_compiler.hashlife.tiles.tile_context import (
        ChildContext,
        PrimitiveTileResult,
        ResultSemantics,
    )
    from number_compiler.hashlife.tiles.tile_ports import ResultWiring
    from number_compiler.hashlife.tiles.tile_result_records import (
        CompletedResult,
        PoweredResultKey,
    )
    from number_compiler.hashlife.tiles.tile_results import ResultLease
    from number_compiler.hashlife.tiles.tiles import TileID
    from number_compiler.resources.causal_types import CausalPrefix
    from number_compiler.resources.ledger import ResourceLedger


class FinitePairTransfer(ABC):
    """Explicit runtime extension for one family-owned finite pair transfer.

    The shared causal driver knows only this bounded contract. Family-specific
    finite morphisms, alphabets and carry laws live behind the injected object.
    Instances belong to one scheduler ledger and clear source-bound bindings
    when a causal query releases its workspace.
    """

    def __init__(self, ledger: ResourceLedger) -> None:
        self.ledger = ledger

    @abstractmethod
    def transfer(
        self,
        engine: CausalTileEngine,
        action: FieldCellActionID,
        side: int,
        prefix: CausalPrefix,
        opposite: object,
        consumer: object,
    ) -> int | None:
        """Consume an admitted primitive pair or decline it with ``None``."""

    @abstractmethod
    def clear_bindings(self) -> None:
        """Release query-bound source references after the driver completes."""


class FinitePairTransferFactory(ABC):
    """Create one family transfer instance for a canonical tile runtime."""

    @abstractmethod
    def create(self, ledger: ResourceLedger) -> FinitePairTransfer:
        """Create a ledger-owned transfer adapter."""


def is_finite_pair_transfer(value: object) -> TypeGuard[FinitePairTransfer]:
    """Retain runtime ABC admission while narrowing an untrusted input."""
    return isinstance(value, FinitePairTransfer)


def is_finite_pair_transfer_factory(
    value: object,
) -> TypeGuard[FinitePairTransferFactory]:
    """Retain runtime factory admission while narrowing an untrusted input."""
    return isinstance(value, FinitePairTransferFactory)


@dataclass(frozen=True, slots=True)
class FamilyTileHooks:
    """Explicit, typed extension supplied by a sequence-family owner.

    The shared scheduler never discovers family behavior from attribute names
    or imports a sequence package.  A family passes this record at the runtime
    boundary; the exact effect type and cloned result are checked before the
    shared kernel accepts them.
    """

    effect_type: type[BlockEffect]
    clone_effect: Callable[[BlockEffect], BlockEffect]
    certified_program_leaf: Callable[[BlockEffect], tuple[int, int] | None] | None
    spatial_events_add: bool
    make_support_arena: Callable[[int, ResourceLedger], OrderedBooleanSupportArena]
    primitive_support: Callable[
        [TileScheduler, FieldCellActionID, TileID, tuple[int, ...]],
        OrderedBooleanSupport | None,
    ]
    complete_clock: Callable[
        [TileScheduler, PoweredResultKey, bool], ResultLease | None
    ]
    initial_event_shift: Callable[
        [TileScheduler, PoweredResultKey], tuple[FieldCellActionID, int] | None
    ]
    observe_primitive: Callable[[PrimitiveKernel, int, int, int], tuple[int, ...]]
    observe_source_tile: Callable[
        [TileScheduler, FieldCellActionID, TileID, int, int],
        tuple[TemporalCocycle, OrderedBooleanSupport | None],
    ]
    support_symbol: Callable[
        [TileScheduler, FieldCellActionID, int, tuple[int, ...]],
        OrderedBooleanSupport | None,
    ]
    observe_symbol: Callable[
        [PrimitiveTileKernelAdapter, FieldCellActionID, int, object, tuple[int, ...]],
        TemporalCocycle | None,
    ]
    compile_leaf_output: Callable[
        [
            PrimitiveTileKernelAdapter,
            PrimitiveKernel,
            int,
            tuple[FinitePort, ...],
            FinitePort,
            FinitePort,
            AtomSort,
        ],
        FactoredFunctionID,
    ]

    def __post_init__(self) -> None:
        if (
            not is_runtime_instance(self.effect_type, type)
            or self.effect_type is BlockEffect
        ):
            raise TypeError("family tile hook requires an exact effect type")
        if self.certified_program_leaf is not None and not callable(
            self.certified_program_leaf
        ):
            raise TypeError("family certificate leaf verifier must be callable")
        if type(self.spatial_events_add) is not bool:
            raise TypeError("family spatial-event flag must be Boolean")
        if any(
            not callable(callback)
            for callback in (
                self.clone_effect,
                self.make_support_arena,
                self.primitive_support,
                self.complete_clock,
                self.initial_event_shift,
                self.observe_primitive,
                self.observe_source_tile,
                self.support_symbol,
                self.observe_symbol,
                self.compile_leaf_output,
            )
        ):
            raise TypeError("family tile hooks require callable implementations")

    def owns_effect(self, effect: BlockEffect) -> bool:
        return type(effect) is self.effect_type

    def program_leaf_counts(self, effect: BlockEffect) -> tuple[int, int] | None:
        verifier = self.certified_program_leaf
        if verifier is None:
            return None
        result = verifier(effect)
        if result is None:
            return None
        if (
            type(result) is not tuple
            or len(result) != 2
            or any(type(value) is not int or value < 0 for value in result)
        ):
            raise TypeError("family certificate callback returned invalid counts")
        return result

    def clone(self, effect: BlockEffect) -> BlockEffect:
        if not self.owns_effect(effect):
            raise TypeError("family hook received a foreign primitive effect")
        clone = self.clone_effect(effect)
        if type(clone) is not self.effect_type:
            raise TypeError("family hook returned a noncanonical primitive effect")
        if _effect_key(clone) != _effect_key(effect):
            raise ValueError("family effect clone changed semantic authority")
        return clone

    def support_arena(
        self, max_nodes: int, ledger: ResourceLedger
    ) -> OrderedBooleanSupportArena:
        arena = self.make_support_arena(max_nodes, ledger)
        if (
            not is_runtime_instance(arena, OrderedBooleanSupportArena)
            or arena.ledger is not ledger
        ):
            raise ValueError("family support arena has another resource owner")
        return arena

    def physical_support(
        self,
        scheduler: TileScheduler,
        action: FieldCellActionID,
        source: TileID,
        ports: tuple[int, ...],
    ) -> OrderedBooleanSupport | None:
        support = self.primitive_support(scheduler, action, source, ports)
        if support is not None:
            if not is_runtime_instance(support, OrderedBooleanSupport):
                raise TypeError("family hook returned an invalid support node")
            support.owner.validate(support)
        return support

    def source_tile_observation(
        self,
        scheduler: TileScheduler,
        action: FieldCellActionID,
        source: TileID,
        left: int,
        right: int,
    ) -> tuple[TemporalCocycle, OrderedBooleanSupport | None]:
        observation, support = self.observe_source_tile(
            scheduler, action, source, left, right
        )
        if type(observation) is not TemporalCocycle:
            raise TypeError("family source observer returned another cocycle")
        if support is not None:
            if not is_runtime_instance(support, OrderedBooleanSupport):
                raise TypeError("family source observer returned an invalid support")
            support.owner.validate(support)
        return observation, support

    def symbol_support(
        self,
        scheduler: TileScheduler,
        action: FieldCellActionID,
        symbol: int,
        ports: tuple[int, ...],
    ) -> OrderedBooleanSupport | None:
        support = self.support_symbol(scheduler, action, symbol, ports)
        if support is not None:
            if not is_runtime_instance(support, OrderedBooleanSupport):
                raise TypeError("family symbol observer returned an invalid support")
            support.owner.validate(support)
        return support

    def finish_clock(
        self,
        scheduler: TileScheduler,
        key: PoweredResultKey,
        *,
        whole_output: bool,
    ) -> ResultLease | None:
        from number_compiler.hashlife.tiles.tile_results import ResultLease

        result = self.complete_clock(scheduler, key, whole_output)
        if result is None:
            return None
        if type(result) is not ResultLease:
            raise TypeError("family clock completion returned another lease type")
        if (
            result.audit_snapshot().issuer is not scheduler.results
            or result.audit_snapshot().key != key
        ):
            raise ValueError("family clock completion returned a foreign result")
        _ = result.result
        return result

    def shifted_event(
        self, scheduler: TileScheduler, key: PoweredResultKey
    ) -> tuple[FieldCellActionID, int] | None:
        return self.initial_event_shift(scheduler, key)


class TileExecutionAdapter(Protocol):
    """Fixed-interface family law consumed by the shared scheduler."""

    complete_via_midpoint_tiles: bool
    family_hooks: FamilyTileHooks | None

    def validate_action(self, action: FieldCellActionID) -> None: ...

    def validate_wiring(
        self,
        action: FieldCellActionID,
        wiring: ResultWiring,
    ) -> None: ...

    def action_children(
        self,
        action: FieldCellActionID,
    ) -> tuple[FieldCellActionID, FieldCellActionID] | None: ...

    def action_cocycle(self, action: FieldCellActionID) -> TemporalCocycle: ...

    def leaf_observation(
        self,
        action: FieldCellActionID,
        source: TileID,
        interface: LocalInterfaceID,
        ports: tuple[int, ...],
    ) -> TemporalCocycle: ...

    def leaf_interface(
        self,
        action: FieldCellActionID,
        source: TileID,
        wiring: ResultWiring,
    ) -> LocalInterfaceID: ...

    def apply_leaf(
        self,
        interface: LocalInterfaceID,
        ports: tuple[int, ...],
    ) -> PrimitiveTileResult: ...

    def child_context(
        self,
        action: FieldCellActionID,
        parent: TileID,
        left: TileID,
        right: TileID,
        ports: tuple[int, ...],
        wiring: ResultWiring,
        side: int,
    ) -> ChildContext: ...

    def join_semantics(
        self,
        action: FieldCellActionID,
        parent: TileID,
        ports: tuple[int, ...],
        wiring: ResultWiring,
        left: CompletedResult,
        right: CompletedResult,
    ) -> ResultSemantics: ...

    def temporal_before_context(
        self,
        action: FieldCellActionID,
        before: FieldCellActionID,
        original_ports: tuple[int, ...],
        wiring: ResultWiring,
    ) -> ChildContext: ...

    def temporal_after_context(
        self,
        action: FieldCellActionID,
        after: FieldCellActionID,
        before_result: CompletedResult,
        original_ports: tuple[int, ...],
        wiring: ResultWiring,
    ) -> ChildContext: ...

    def temporal_semantics(
        self,
        action: FieldCellActionID,
        before: CompletedResult,
        after: CompletedResult,
        original_ports: tuple[int, ...],
        wiring: ResultWiring,
    ) -> ResultSemantics: ...

    def output_active(
        self,
        action: FieldCellActionID,
        source: TileID,
        ports: tuple[int, ...],
        wiring: ResultWiring,
    ) -> bool: ...


__all__ = [
    "FamilyTileHooks",
    "TileExecutionAdapter",
    "is_finite_pair_transfer",
    "is_finite_pair_transfer_factory",
]
