"""Publication tests distinguish complete semantic results from recipes."""

from __future__ import annotations

from dataclasses import replace
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.semantic_identity import SemanticIdentity
from number_compiler.arithmetic.functions.finite_function_types import (
    BOOL,
    AtomSort,
    FinitePort,
    FunctionSignature,
)
from number_compiler.arithmetic.functions.finite_port_action import PortVariable
from number_compiler.arithmetic.functions.semantic_functions import (
    SemanticFunctionArena,
)
from number_compiler.arithmetic.radix_division import SymbolicBinaryDivisionEffect
from number_compiler.hashlife.actions.field_actions import FieldCellActionID
from number_compiler.hashlife.execution.tile_kernel import PrimitiveTileKernelAdapter
from number_compiler.hashlife.interfaces.diamond_quotient import (
    DiamondQuotientArena,
)
from number_compiler.hashlife.interfaces.semantic_structures import (
    COMPONENT_ROLES,
    LocalInterfaceID,
    MacroComponents,
    MacroInterface,
    StructureArena,
    StructureID,
)
from number_compiler.hashlife.observation.tile_projection import LazyProjection
from number_compiler.hashlife.tiles.tile_context import TemporalCocycle
from number_compiler.resources.ledger import ResourceLedger

if TYPE_CHECKING:
    from number_compiler.arithmetic.functions.finite_function_types import (
        SemanticFunctionID,
    )
    from number_compiler.hashlife.actions.diamond_actions import (
        PortSignatureID,
    )


def setup_arena() -> tuple[
    ResourceLedger,
    SemanticFunctionArena,
    DiamondQuotientArena,
    FinitePort,
    PortSignatureID,
    MacroComponents,
    SemanticFunctionID,
    SemanticFunctionID,
    SemanticFunctionID,
]:
    ledger = ResourceLedger()
    functions = SemanticFunctionArena(ledger)
    arena = DiamondQuotientArena(functions)
    port = FinitePort(PortVariable(0, 0, "carry", 0), 2)
    inputs = (port,)
    signature = FunctionSignature(inputs, BOOL)
    zero, one = functions.atom(signature, 0), functions.atom(signature, 1)
    variable = functions.variable(inputs, port, BOOL)
    interface = MacroInterface(
        SemanticIdentity("test-v1", ("complete-test-kernel",)),
        inputs,
        (BOOL,) * len(COMPONENT_ROLES),
        one,
    )
    declared = arena.intern_interface(interface)
    components = MacroComponents(*(zero for _ in COMPONENT_ROLES))
    return (
        ledger,
        functions,
        arena,
        port,
        declared,
        components,
        zero,
        one,
        variable,
    )


def restricted_setup() -> tuple[
    ResourceLedger,
    DiamondQuotientArena,
    PortSignatureID,
    MacroComponents,
    MacroComponents,
]:
    ledger, functions, arena, _, signature, components, zero, one, variable = (
        setup_arena()
    )
    allowed = functions.ite(variable, zero, one)
    restricted = arena.intern_interface(
        replace(arena.interface(signature), admissible=allowed)
    )
    return ledger, arena, restricted, components, replace(components, output=variable)


def zero_atoms(arena: DiamondQuotientArena, port: FinitePort) -> MacroComponents:
    bit = arena.structures.bits.constant(FunctionSignature((port,), BOOL), 0)
    atom = arena.structures.atom(bit)
    return MacroComponents(*(atom for _ in COMPONENT_ROLES))


def division_interface(
    projection: LazyProjection,
) -> tuple[
    PrimitiveTileKernelAdapter,
    FieldCellActionID,
    LocalInterfaceID,
    DiamondQuotientArena,
]:
    adapter = projection.scheduler.adapter
    assert type(adapter) is PrimitiveTileKernelAdapter
    action = adapter.admit(SymbolicBinaryDivisionEffect(257), cocycle=TemporalCocycle())
    interface = adapter.compile_interface(
        action, projection.validated_application().source, adapter.wiring(action)
    )
    return adapter, action, interface, projection.scheduler.results.interfaces


def curried_increment(
    structures: StructureArena, x: FinitePort, y: FinitePort, word: AtomSort
) -> StructureID:
    bits = structures.bits
    left = bits.variable((x, y), x, word)
    right = bits.variable((x, y), y, BOOL)
    return structures.curry(structures.atom(bits.add(left, right, word)), (y,))
