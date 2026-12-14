"""Q19 source acquisition must respect shared CONCAT as well as REPEAT."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)
from number_compiler.sequences.reverse_add.execution.q19_punctured_producer import (
    PuncturedPairProducer,
)
from tests.sequences.reverse_add.execution.test_q19_punctured_spatial_repeat_power import (
    literal_step,
)


@pytest.mark.parametrize("uniform", (False, True))
def test_shared_concat_source_stays_compressed(
    uniform: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    low: tuple[int, ...] = (10, 10) if uniform else (10, 11)
    high = low[::-1]
    for _ in range(8):
        low, high = low + high, high + low
    digits = (9,) * len(low) + tuple(coefficient - 9 for coefficient in reversed(low))
    owner = ReversePairQ19OutputOwner(ResourceLedger(), digits, base=10)
    try:
        arena = owner.arena
        a = arena.word((10, 10) if uniform else (10, 11))
        b = arena.word((10, 10) if uniform else (11, 10))
        for _ in range(8):
            a, b = arena.concat(a, b), arena.concat(b, a)
        root = arena.concat_many((arena.terminal(19), a, arena.terminal(21)))
        source = owner.publish(owner.candidate(root, 1))
        assert tuple(owner.iter_digits(source)) == tuple(
            owner.iter_digits(owner.initial)
        )
        expected = tuple(owner.iter_digits(source))
        for _ in range(4):
            expected = literal_step(expected)
        if not uniform:

            def forbid(self: object, root: int) -> Never:
                raise AssertionError("expanded a nonuniform shared CONCAT source")

            monkeypatch.setattr(PuncturedPairProducer, "_coefficient_runs", forbid)
        result = owner.apply_punctured_pair_block(source, steps=4)
        assert tuple(owner.iter_digits(result)) == expected
        if uniform:
            assert (
                owner.ledger.counters[
                    keys.REVERSE_Q19_PUNCTURED_INPUT_GRAMMAR_NODES_VISITED
                ]
                <= 5
            )
        else:
            assert (
                owner.ledger.counters[
                    keys.REVERSE_Q19_PUNCTURED_SPATIAL_PROJECTOR_STEPS
                ]
                == 4
            )
            assert (
                owner.ledger.counters.get(
                    keys.REVERSE_Q19_PUNCTURED_INPUT_GRAMMAR_NODES_VISITED, 0
                )
                == 0
            )
    finally:
        owner.dispose()
    assert owner.ledger.nodes == owner.ledger.entries == 0
