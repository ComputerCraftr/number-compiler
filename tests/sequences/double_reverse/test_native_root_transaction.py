"""Scheduler publication must not leak a provisional reflected endpoint."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.carry import native_reverse_actions
from number_compiler.hashlife.execution import source_image_application
from number_compiler.sequences.double_reverse import (
    source_adapter,
    temporal_carry_spacetime,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def test_failed_composite_publication_preserves_original_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with DoubleReverseTerm(196, 2) as term:
        arena = term.temporal_engine.arena
        checkpoint = len(arena.nodes)

        def interrupt(*_args: object, **_kwargs: object) -> object:
            assert len(arena.nodes) > checkpoint
            raise KeyboardInterrupt("source image publication interrupted")

        with monkeypatch.context() as patch:
            patch.setattr(source_image_application, "_publish_candidate", interrupt)
            with pytest.raises(KeyboardInterrupt, match="source image publication"):
                term.materialize(max_bits=4096)
        assert len(arena.nodes) == checkpoint
        assert term.materialize(max_bits=4096) == 5662
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0


def test_capped_root_declines_before_native_allocation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        raise AssertionError("capped root tried native allocation")

    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", raising=False)
    monkeypatch.setattr(temporal_carry_spacetime, "_reflected_kernel", forbidden)
    monkeypatch.setattr(native_reverse_actions, "_load", forbidden)
    with DoubleReverseTerm(
        196, 4096, max_state_bits=8192, max_cache_entries=50_000
    ) as term:
        assert term.materialize(max_bits=8192) > 0
        assert term.resource_ledger.counters.get("native_diagonal_tiles", 0) == 0
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0


def test_root_native_candidate_remains_provisional_until_publication(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 196
    expected = source
    for _ in range(512):
        expected = 2 * int(str(expected)[::-1])
    with DoubleReverseTerm(source, 512, max_state_bits=8192) as term:
        arena = term.temporal_engine.arena
        checkpoint = len(arena.nodes)
        calls: list[int] = []

        def candidate(
            adapter: source_adapter.DoubleReverseSourceAdapter, ticks: int
        ) -> int:
            calls.append(ticks)
            return adapter.arena.word((1, 2, 3, 4, 5))

        def interrupt(*_args: object, **_kwargs: object) -> object:
            assert calls == [512]
            raise KeyboardInterrupt("root native publication interrupted")

        with monkeypatch.context() as patch:
            patch.setattr(source_adapter, "try_native_root_endpoint", candidate)
            patch.setattr(source_image_application, "_publish_candidate", interrupt)
            with pytest.raises(KeyboardInterrupt, match="root native publication"):
                term.materialize(max_bits=8192)
        assert len(arena.nodes) == checkpoint
        assert term.materialize(max_bits=8192) == expected
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0
