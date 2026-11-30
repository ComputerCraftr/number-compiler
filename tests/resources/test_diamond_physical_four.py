"""Compare live Collatz points with an independent four-step port oracle."""

from itertools import product

import pytest

from devtools.experiments.collatz.generate_physical_collatz_four_kernel import build
from number_compiler.hashlife.actions.lazy_compiler import LazyCompiler
from number_compiler.hashlife.observation.hashlife_projection import HashLifeBlockIndex
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.execution.compilation import (
    compile_collatz_physical_power,
)
from number_compiler.sequences.collatz.execution.tile_family_hooks import (
    collatz_runtime_tile_hooks,
)


def _four_step_word(table: bytes, source: tuple[int, ...]) -> tuple[int, ...]:
    right = 0
    inlets: list[int] = []
    for symbol in reversed(source):
        inlets.append(right)
        right = table[167 + 3 * right + symbol]
    left = 0
    output: list[int] = []
    for symbol, inlet in zip(source, reversed(inlets), strict=True):
        output.append(table[437 + (3 * left + symbol) * 90 + inlet])
        left = table[17 + 3 * left + symbol]
    return tuple(output)


@pytest.mark.parametrize(
    "full_grid", [False, pytest.param(True, marks=pytest.mark.validation)]
)
def test_live_primitive_power_matches_four_step_ports(full_grid: bool) -> None:
    table = build()
    sources = (
        tuple(product((0, 1), repeat=4))
        if full_grid
        else ((0, 0, 0, 0), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1))
    )
    for bits in sources:
        source = (*bits, 1)
        compiler = LazyCompiler(
            ResourceLedger(), family_hooks=collatz_runtime_tile_hooks()
        )
        effect = compile_collatz_physical_power(compiler, 4).root
        assert effect is not None
        index = HashLifeBlockIndex(
            effect, source, logical_length=16, ledger=compiler.ledger, compiler=compiler
        )
        expected = _four_step_word(table, (*source, *(2,) * (16 - len(source))))
        assert tuple(index.direct_powered_point(i) for i in range(8)) == expected[:8]
