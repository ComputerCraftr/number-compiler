"""Finite C^4 arithmetic oracle from an independent composition of port equations."""

from __future__ import annotations

from devtools.verification.block_composed import ComposedBlockEffect
from devtools.verification.block_power import compose_block_effects
from number_compiler.arithmetic.contracts.block_effect import (
    BlockContextBudget,
    BoundarySide,
    _state_key,
)
from number_compiler.sequences.collatz.execution.block_power import (
    CollatzPhysicalBlockEffect,
)
from number_compiler.sequences.collatz.execution.tile_family_hooks import (
    collatz_runtime_tile_hooks,
)


def build() -> bytes:
    budget = BlockContextBudget()
    c1 = CollatzPhysicalBlockEffect()
    hooks = collatz_runtime_tile_hooks()
    c2 = compose_block_effects(c1, c1, budget=budget, family_hooks=hooks)
    effect = ComposedBlockEffect(c2, c2, budget=budget, _force_functional=True)
    left = effect.boundary_universe(BoundarySide.LEFT)
    right = effect.boundary_universe(BoundarySide.RIGHT)
    assert (
        left is not None and right is not None and (len(left), len(right)) == (50, 90)
    )
    domains = (left, right)
    indices = tuple(
        {_state_key(state): index for index, state in enumerate(domain)}
        for domain in domains
    )
    transitions = tuple(
        bytes(
            indices[int(side)][_state_key(effect.advance(side, state, symbol))]
            for state in domains[int(side)]
            for symbol in range(3)
        )
        for side in BoundarySide
    )
    outputs = bytes(
        effect.emit(lstate, symbol, rstate)
        for lstate in left
        for symbol in range(3)
        for rstate in right
    )
    header = b"PC4KERN1" + bytes((2, 2, 4, 50, 90, 0, 0, 8, 7))
    assert all(
        indices[int(side)][_state_key(effect.initial(side))] == 0
        for side in BoundarySide
    )
    return header + transitions[0] + transitions[1] + outputs
