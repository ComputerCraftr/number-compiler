"""Primitive summary admission and public generic midpoint boundaries."""

from array import array
from typing import Never, cast

import pytest

from number_compiler.arithmetic.contracts.block_kernel import (
    FiniteBlockEffect,
)
from number_compiler.arithmetic.contracts.source_geometry import SourceGeometry
from number_compiler.hashlife.actions.lazy_compiler import LazyCompiler
from number_compiler.hashlife.observation.hashlife_projection import HashLifeBlockIndex
from number_compiler.hashlife.observation.tile_projection import LazyProjection
from number_compiler.resources.ledger import ResourceLedger
from tests.support.diamond_runtime import oracle


def test_public_custom_finite_composition_uses_diamonds_without_future_tiles(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kernel = FiniteBlockEffect(
        base=2,
        exponent=1,
        left_count=2,
        right_count=2,
        alphabet_size=4,
        initial_left=0,
        initial_right=0,
        left_transitions=array(
            "H",
            [
                state ^ (symbol & 1) if symbol < 3 else state
                for state in range(2)
                for symbol in range(4)
            ],
        ),
        right_transitions=array(
            "H",
            [
                state ^ (symbol & 1) if symbol < 3 else state
                for state in range(2)
                for symbol in range(4)
            ],
        ),
        outputs=bytes(
            symbol ^ left ^ right if symbol < 3 else 3
            for left in range(2)
            for symbol in range(4)
            for right in range(2)
        ),
        kernel_name="custom-bilateral-parity",
        storage_bytes=48,
        uncompressed_bytes=48,
        blank_left_tail=0,
        blank_right_tail=0,
        stable_blank_output=True,
    )
    values, length = (1, 0, 1), 8
    expected = oracle(kernel, values, length, 3)
    compiler = LazyCompiler(ResourceLedger())
    effect = compiler.power(kernel, 3).root
    assert effect is not None

    def forbidden(*args: object, **kwargs: object) -> Never:
        raise AssertionError(
            "generic point path fell back or allocated exact future geometry"
        )

    index = HashLifeBlockIndex(effect, values, logical_length=length)
    assert isinstance(index.audit_snapshot().lazy_application, LazyProjection)
    import number_compiler.arithmetic.fields.dyadic_tile as tiles

    monkeypatch.setattr(tiles, "leaf", forbidden)
    monkeypatch.setattr(tiles, "join", forbidden)
    geometry = cast(SourceGeometry, object.__getattribute__(index, "_source_geometry"))
    before = tuple(geometry.nodes.items())
    assert [
        index.direct_powered_point(position) for position in range(length)
    ] == expected
    assert index.direct_active_width() == max(
        (index + 1 for index, value in enumerate(expected) if value != 3), default=0
    )
    assert tuple(geometry.nodes.items()) == before
