"""Source-bound whole tiles in the physical 2rev10 endpoint."""

from __future__ import annotations

from random import Random

import pytest

from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from number_compiler.sequences.double_reverse import (
    temporal_carry_spacetime,
    translated_source,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_types import DoubleReverseSource
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from tests.support.private_attributes import private_test_attribute


def _seed(left: str, right: str, *, mutation: bool = False) -> int:
    rng = Random(1718)
    tiles = ("029703297", "029702967")
    source = left + "".join(tiles[rng.randrange(2)] for _ in range(100)) + right
    if mutation:
        source = source[:450] + "5" + source[451:]
    return int(source)


@pytest.mark.parametrize(
    "edges", (("17", "42"), ("17", "68"), ("48", "42"), ("49", "88"))
)
def test_whole_translating_tiles_cover_distinct_physical_cuts(
    edges: tuple[str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _seed(*edges)
    expected = reverse_multiply_literal(seed, 128, 2)
    original_tile = translated_source.translated_power_tile
    offsets: list[int] = []
    native_calls = 0

    def record_tile(
        engine: DoubleReverseTemporalHashlife,
        root: int,
        steps: int,
        offset: int,
        certified: bool,
    ) -> int | None:
        result = original_tile(engine, root, steps, offset, certified)
        if result is not None:
            offsets.append(offset)
        return result

    def native(*_args: object, **_kwargs: object) -> None:
        nonlocal native_calls
        native_calls += 1

    monkeypatch.setattr(translated_source, "translated_power_tile", record_tile)
    monkeypatch.setattr(
        temporal_carry_spacetime, "try_native_reflected_endpoint", native
    )
    with DoubleReverseTerm(seed, 128) as term:
        assert term.materialize(max_bits=4096) == expected
        metrics = term.metrics()
        assert len(set(offsets)) >= 2
        assert metrics["double_reverse_translated_whole_tile_hits"] == len(offsets)
        assert metrics["double_reverse_translated_whole_tile_digits"] == 128 * len(
            offsets
        )
        assert native_calls == 0


def test_changed_strip_refuses_whole_action_and_keeps_exact_endpoint() -> None:
    seed = _seed("17", "88", mutation=True)
    expected = reverse_multiply_literal(seed, 128, 2)
    with DoubleReverseTerm(seed, 128) as term:
        assert term.materialize(max_bits=4096) == expected
        assert term.metrics().get("double_reverse_translated_whole_tile_hits", 0) == 0


def test_source_phase_mutation_rejects_powered_action() -> None:
    seed = _seed("17", "88")
    with DoubleReverseTerm(seed, 128) as term:
        engine = term.temporal_engine
        source = private_test_attribute(term, "_source")
        assert isinstance(source, DoubleReverseSource)
        root = source.root
        phase = engine.certify(root)
        assert phase is not None
        with pytest.raises(ValueError, match="uncertified"):
            engine.advance_action(root, 64, (phase + 1) % 4)


def test_successor_action_composes_across_distinct_source_roots() -> None:
    seed = _seed("17", "88")
    expected = reverse_multiply_literal(seed, 128, 2)
    with DoubleReverseTerm(seed, 128) as term:
        engine = term.temporal_engine
        source = private_test_attribute(term, "_source")
        assert isinstance(source, DoubleReverseSource)
        root = source.root
        phase = engine.certify(root)
        assert phase is not None
        first = engine.advance_action(root, 32, phase)
        second = engine.advance_action(
            engine.root_of(first.target), 32, first.phase_out
        )
        joined = first.then(second)
        full = engine.advance_action(root, 64, phase)
        assert joined.phase_out == full.phase_out
        assert (joined.left_births, joined.right_births) == (
            full.left_births,
            full.right_births,
        )
        for action in (joined, full):
            digits = engine.arena.materialize(engine.root_of(action.target))
            assert int("".join(map(str, digits))) == expected
        assert term.metrics()["double_reverse_translated_whole_tile_hits"] > 2


def test_whole_source_authority_precedes_native_root(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import source_adapter

    seed = int("17" + "029703297" * 230 + "88")
    expected = reverse_multiply_literal(seed, 512, 2)

    def reject_native(*_args: object, **_kwargs: object) -> None:
        pytest.fail("native root opened before the certified source band")

    monkeypatch.setattr(source_adapter, "try_native_root_endpoint", reject_native)
    with DoubleReverseTerm(seed, 512, max_steps=512, max_state_bits=8192) as term:
        assert term.materialize(max_bits=8192) == expected
        assert term.metrics()["double_reverse_translated_whole_tile_hits"] == 2
