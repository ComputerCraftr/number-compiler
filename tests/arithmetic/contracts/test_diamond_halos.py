"""Right-context clipping is a certified dependency bound, not a width guess."""

from itertools import product
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockEffect
from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
from number_compiler.hashlife.actions.lazy_compiler import LazyCompiler
from number_compiler.hashlife.observation.hashlife_projection import HashLifeBlockIndex
from number_compiler.projection.digit_terminal import DigitNormalizeBlockEffect
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.execution.block_power import (
    CollatzPhysicalBlockEffect,
)
from number_compiler.sequences.collatz.execution.tile_family_hooks import (
    collatz_tile_hooks_for_effect,
)
from tests.support.diamond_halos import suffix_parity
from tests.support.diamond_runtime import oracle


def _index(
    effect: BlockEffect, source: tuple[int, ...], length: int, steps: int
) -> HashLifeBlockIndex:
    hooks = collatz_tile_hooks_for_effect(effect)
    ledger = ResourceLedger()
    compiler = LazyCompiler(ledger, family_hooks=hooks)
    root = compiler.power(effect, steps).root
    assert root is not None
    return HashLifeBlockIndex(
        root, source, logical_length=length, ledger=ledger, compiler=compiler
    )


_EFFECTS = (
    CollatzPhysicalBlockEffect(),
    BaseBlockEffect(2),
    DigitNormalizeBlockEffect(2),
    suffix_parity(),
)


def _check_halos(effect: BlockEffect, sources: tuple[tuple[int, ...], ...]) -> None:
    for values in sources:
        for count in (1, 2, 3):
            index = _index(effect, values, 8, count)
            expected = oracle(effect, values, 8, count)
            assert [
                index.direct_powered_point(position) for position in (0, 2, 3, 7)
            ] == [expected[p] for p in (0, 2, 3, 7)]


@pytest.mark.parametrize("effect", _EFFECTS)
def test_primitive_and_composed_halos_at_binary_boundaries(
    effect: BlockEffect,
) -> None:
    _check_halos(effect, ((0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1)))


@pytest.mark.exhaustive
@pytest.mark.parametrize("effect", _EFFECTS)
def test_primitive_and_composed_halos_preserve_all_small_binary_inputs(
    effect: BlockEffect,
) -> None:
    _check_halos(effect, tuple(product((0, 1), repeat=3)))


def test_unknown_suffix_memory_keeps_the_distant_original_context() -> None:
    effect = suffix_parity()
    for final in (0, 1):
        source = (0,) * 31 + (final,)
        index = _index(effect, source, 32, 1)
        assert index.direct_powered_point(0) == final
        assert index.direct_powered_point(30) == final
        assert index.direct_powered_point(31) == final


@pytest.mark.validation  # Seeded random effect/count/source/distant-position grid.
def test_random_distant_queries_preserve_composed_midpoint_contexts() -> None:
    random = Random(913)
    for effect in (CollatzPhysicalBlockEffect(), BaseBlockEffect(3), suffix_parity()):
        for count in (1, 2, 4):
            source = tuple(random.randrange(effect.blank) for _ in range(13))
            index = _index(effect, source, 24, count)
            expected = oracle(effect, source, 24, count)
            for position in (0, 7, 12, 13, 22, 23):
                assert index.direct_powered_point(position) == expected[position]
