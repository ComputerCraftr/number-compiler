"""Read-only family-effect audit capabilities from admitted compilers."""

from collections.abc import Iterable

from number_compiler.arithmetic.contracts.block_effect import BlockEffect
from number_compiler.hashlife.actions.lazy_compiler import LazyCompiler
from number_compiler.hashlife.execution.tile_execution_adapter import FamilyTileHooks


class FamilyEffectPayloadAudit:
    def __init__(self, roots: Iterable[object]) -> None:
        self.effect_types: set[type[BlockEffect]] = {
            root.family_hooks.effect_type
            for root in roots
            if type(root) is LazyCompiler and type(root.family_hooks) is FamilyTileHooks
        }
