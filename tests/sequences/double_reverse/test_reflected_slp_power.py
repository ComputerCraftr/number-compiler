"""Source-checked SLP execution of padded reflected multiplication."""

from __future__ import annotations

from collections.abc import Callable

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import (
    SLPNodeArena,
    fold_slp_interval,
)
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.automata.temporal_cone import (
    CarrySpacetimePower,
    TemporalSquareScratchReservation,
)
from number_compiler.arithmetic.carry.reflected_h_power import (
    padded_h_cell,
    padded_h_publish,
)
from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
    normalize_reflected_cell_slp,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import LedgerReservation


@pytest.mark.parametrize("multiplier", [2, 5])
@pytest.mark.parametrize("span", [1, 2, 4, 8, 16])
@pytest.mark.parametrize("cells", [(50,), (0, 14, 20), (12, 90, 30, 45)])
def test_slp_cells_match_exact_tuple_action(
    multiplier: int, span: int, cells: tuple[int, ...]
) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-cells", "grammar")
    try:
        root = arena.word(cells)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=lambda a, b: padded_h_cell(a, b, multiplier),
            )
            try:
                actual = bank.advance_blocks_slp(arena, root, span)
                assert arena.materialize(actual) == bank.advance_blocks(cells, span)
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("stream_inlet", [True, False])
@pytest.mark.parametrize("span", [1, 4])
def test_literal_slp_streams_or_uses_exact_slices(
    monkeypatch: pytest.MonkeyPatch, stream_inlet: bool, span: int
) -> None:
    if not stream_inlet:

        def refuse_optional(
            _scratch: TemporalSquareScratchReservation, _entries: int, _nodes: int
        ) -> bool:
            return False

        monkeypatch.setattr(
            TemporalSquareScratchReservation, "try_acquire", refuse_optional
        )
    ledger = ResourceLedger()
    owner = ledger.register("reflected-unaligned", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-cells", "grammar")
    cells = (12, 98, 20, 31, 57, 4, 8)
    try:
        root = arena.word(cells)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=lambda a, b: padded_h_cell(a, b, 2),
            )
            try:
                endpoint = bank.advance_blocks_slp(arena, root, span)
                assert arena.materialize(endpoint) == bank.advance_blocks(cells, span)
                if stream_inlet:
                    assert bank.stats.source_traversal_tasks == 2 * len(cells) - 1
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_single_tick_streams_source_without_repeated_interval_discovery(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata import temporal_cone

    ledger = ResourceLedger()
    owner = ledger.register("single-tick", "scratch")
    arena = LedgerSLPArena(ledger, "single-tick-source", "grammar")
    cells = tuple((37 * index + 11) % 100 for index in range(83))
    original = fold_slp_interval
    try:
        root = arena.word(cells)

        def checked(
            source: SLPNodeArena,
            node: int,
            begin: int,
            end: int,
            *,
            identity: int,
            length: Callable[[int], int],
            full_value: Callable[[int, bool], int],
            compose: Callable[[int, int], int],
            repeat: Callable[[int, int], int],
            on_visit: Callable[[], None] | None = None,
        ) -> int:
            if source is arena and node == root:
                raise AssertionError("source interval discovery was repeated")
            return original(
                source,
                node,
                begin,
                end,
                identity=identity,
                length=length,
                full_value=full_value,
                compose=compose,
                repeat=repeat,
                on_visit=on_visit,
            )

        monkeypatch.setattr(temporal_cone, "fold_slp_interval", checked)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 5)
            )
            try:
                output = bank.advance_blocks_slp(arena, root, 1)
                assert arena.materialize(output) == bank.advance_blocks(cells, 1)
                assert bank.stats.source_traversal_tasks > 0
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_slp_tile_reuse_checks_arena_and_generation() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    first = LedgerSLPArena(ledger, "reflected-first", "grammar")
    second = LedgerSLPArena(ledger, "reflected-second", "grammar")
    try:
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 2)
            )
            try:
                checkpoint = len(first.nodes)
                a = first.word((12, 34))
                b = second.word((56, 78))
                assert a == b
                assert first.materialize(
                    bank.advance_blocks_slp(first, a, 1)
                ) == bank.advance_blocks((12, 34), 1)
                assert second.materialize(
                    bank.advance_blocks_slp(second, b, 1)
                ) == bank.advance_blocks((56, 78), 1)
                first.rollback_unpublished_suffix(checkpoint)
                c = first.word((90, 21))
                assert c == a
                assert first.materialize(
                    bank.advance_blocks_slp(first, c, 1)
                ) == bank.advance_blocks((90, 21), 1)
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        first.dispose()
        second.dispose()
        ledger.mark_disposed(owner)


def test_normalization_skips_zero_repetitions(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import reflected_h_slp_summary

    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-zeros", "grammar")
    visits = 0

    def counted(
        cells: LedgerSLPArena,
        root: int,
        position: int,
        *,
        on_visit: Callable[[], None] | None = None,
    ) -> int:
        nonlocal visits
        visits += 1
        return symbol_at(cells, root, position, on_visit=on_visit)

    try:
        zeros = arena.repeat(arena.terminal(0), 1_000_000)
        root = arena.concat_many((zeros, arena.terminal(13), zeros))
        monkeypatch.setattr(reflected_h_slp_summary, "symbol_at", counted)
        result = normalize_reflected_cell_slp(arena, root, ledger, owner)
        assert arena.materialize(result) == (13,)
        assert visits == 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_zero_edge_search_skips_nonzero_interior(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import reflected_h_power

    ledger = ResourceLedger()
    owner = ledger.register("reflected-edge-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-edge-test", "grammar")
    try:
        zeros = arena.repeat(arena.terminal(0), 1_000_000)
        interior = arena.repeat(arena.word((4, 0, 8, 0)), 100_000)
        root = arena.concat_many((zeros, interior, zeros))

        def forbidden(*args: object, **kwargs: object) -> object:
            raise AssertionError("edge search must not fold the entire DAG")

        monkeypatch.setattr(reflected_h_power, "fold_slp_dag", forbidden)
        result = normalize_reflected_cell_slp(arena, root, ledger, owner)
        assert arena.nodes[result].length == 399_999
        assert symbol_at(arena, result, 0) == 4
        assert symbol_at(arena, result, 399_998) == 8
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_normalization_reuses_shared_zero_dag(monkeypatch: pytest.MonkeyPatch) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("reflected-zero-dag", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-zero-dag", "grammar")
    try:
        left = arena.terminal(0)
        right = arena.concat(left, left)
        for _ in range(28):
            left, right = right, arena.concat(left, right)
        reserve = LedgerReservation.reserve
        visits = 0

        def counted(
            scope: LedgerReservation, *, entries: int = 0, nodes: int = 0
        ) -> None:
            nonlocal visits
            visits += 1
            reserve(scope, entries=entries, nodes=nodes)

        monkeypatch.setattr(LedgerReservation, "reserve", counted)
        result = normalize_reflected_cell_slp(arena, right, ledger, owner)
        assert symbol_at(arena, result, 0) == 0
        assert arena.nodes[result].length == 1
        assert visits < 2_000
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_repeated_cell_slab_reuses_semantic_tiles() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-slab", "grammar")
    try:
        root = arena.repeat(arena.word((13, 47)), 256)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 5)
            )
            try:
                result = bank.advance_blocks_slp(arena, root, 64)
                assert arena.materialize(result) == bank.advance_blocks(
                    (13, 47) * 256, 64
                )
                assert bank.stats.source_traversal_tasks < 64
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("multiplier", [2, 5])
@pytest.mark.parametrize("span", [1, 2, 4, 8])
def test_repeated_inlet_slab_matches_literal_cone(multiplier: int, span: int) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("slp-slab", "scratch")
    arena = LedgerSLPArena(ledger, "slp-slab", "grammar")
    unit = (0, 17, 52, 93, 22, 50, 71, 68)
    try:
        root = arena.repeat(arena.word(unit), 23)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=lambda a, b: padded_h_cell(a, b, multiplier),
            )
            try:
                powered = bank.advance_blocks_slp(arena, root, span)
                assert arena.materialize(powered) == bank.advance_blocks(
                    unit * 23, span
                )
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_million_cell_repeat_does_not_visit_each_block() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("slp-million", "scratch")
    arena = LedgerSLPArena(ledger, "slp-million", "grammar")
    try:
        root = arena.repeat(arena.word((12, 23, 34, 45)), 250_000)
        before = len(arena.nodes)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 5)
            )
            try:
                result = bank.advance_blocks_slp(arena, root, 2)
                reference = bank.advance_blocks((12, 23, 34, 45) * 4, 2)
                assert arena.nodes[result].length == 1_000_002
                assert (
                    tuple(symbol_at(arena, result, index) for index in range(6))
                    == reference[:6]
                )
                assert symbol_at(arena, result, 1_000_001) == reference[-1]
                assert bank.stats.source_traversal_tasks < 100
                assert len(arena.nodes) - before < 120
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_repeated_slab_failure_rolls_back_and_allows_retry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("slp-rollback", "scratch")
    arena = LedgerSLPArena(ledger, "slp-rollback", "grammar")
    try:
        root = arena.repeat(arena.word((12, 23, 34, 45)), 11)
        checkpoint = len(arena.nodes)
        source = arena.materialize(root)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 5)
            )
            calls = 0
            original = LedgerSLPArena.concat

            def failing(self: LedgerSLPArena, left: int, right: int) -> int:
                nonlocal calls
                calls += 1
                if calls == 5:
                    raise RuntimeError("injected SLP publication failure")
                return original(self, left, right)

            try:
                with monkeypatch.context() as patch:
                    patch.setattr(LedgerSLPArena, "concat", failing)
                    with pytest.raises(RuntimeError, match="publication failure"):
                        bank.advance_blocks_slp(arena, root, 2)
                assert len(arena.nodes) == checkpoint
                assert arena.materialize(root) == source
                result = bank.advance_blocks_slp(arena, root, 2)
                assert arena.materialize(result) == bank.advance_blocks(source, 2)
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_tile_publication_reuses_root_and_rejects_recycled_ids(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("slp-publication", "scratch")
    arena = LedgerSLPArena(ledger, "slp-publication", "grammar")
    try:
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch, None, None, cell_action=lambda a, b: padded_h_cell(a, b, 5)
            )
            try:
                tile = bank.pair(12, 53)
                checkpoint = len(arena.nodes)
                first = bank.publish(arena, tile)

                def reject(*_args: object, **_kwargs: object) -> int:
                    raise AssertionError("completed tile was rebuilt")

                with monkeypatch.context() as patch:
                    patch.setattr(LedgerSLPArena, "concat", reject)
                    assert bank.publish(arena, tile) == first
                arena.rollback_unpublished_suffix(checkpoint)
                second = bank.publish(arena, tile)
                assert arena.materialize(second) == (12, 53)
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_slp_publisher_rolls_back_after_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import reflected_h_power

    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-output", "grammar")
    checkpoint = len(arena.nodes)

    def fail(*_args: object, **_kwargs: object) -> int:
        raise RuntimeError("injected output failure")

    try:
        monkeypatch.setattr(reflected_h_power, "decimal_slp_from_cells", fail)
        with pytest.raises(RuntimeError, match="injected output failure"):
            padded_h_publish(
                73,
                128,
                5,
                arena=arena,
                scratch_owner=owner,
                max_state_bits=4096,
                use_slp_power=True,
            )
        assert len(arena.nodes) == checkpoint
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("multiplier", [2, 5])
@pytest.mark.parametrize("seed", [0, 50, 73, 196])
@pytest.mark.parametrize("steps", [128, 129])
def test_slp_publisher_matches_literal(seed: int, steps: int, multiplier: int) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("reflected-test", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-output", "grammar")
    try:
        expected = seed
        for _ in range(steps):
            expected = multiplier * int(str(expected)[::-1])
        root = padded_h_publish(
            seed,
            steps,
            multiplier,
            arena=arena,
            scratch_owner=owner,
            max_state_bits=4096,
            use_slp_power=True,
        )
        assert "".join(map(str, arena.materialize(root))) == str(expected)
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_even_slp_publisher_uses_single_edge_cut(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import reflected_h_power

    ledger = ResourceLedger()
    owner = ledger.register("reflected-even-cut", "scratch")
    arena = LedgerSLPArena(ledger, "reflected-even-cut", "grammar")
    original = symbol_at

    def reject_output_probe(source: LedgerSLPArena, root: int, position: int) -> int:
        if source is arena:
            raise AssertionError("even publication should use one edge cut")
        return original(source, root, position)

    try:
        expected = 50
        for _ in range(128):
            expected = 2 * int(str(expected)[::-1])
        monkeypatch.setattr(reflected_h_power, "symbol_at", reject_output_probe)
        root = padded_h_publish(
            50,
            128,
            2,
            arena=arena,
            scratch_owner=owner,
            max_state_bits=4096,
            use_slp_power=True,
        )
        assert "".join(map(str, arena.materialize(root))) == str(expected)
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
