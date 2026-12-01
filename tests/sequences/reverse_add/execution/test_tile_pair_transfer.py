"""Output morphisms determine next carry responses before exact successors."""

from collections.abc import MutableMapping
from itertools import product
from typing import cast

import pytest

from number_compiler.arithmetic.carry.reverse_port_functions import (
    ReverseRightTransfer,
)
from number_compiler.arithmetic.contracts.block_effect import (
    BlockContextBudgetExceeded,
    BoundarySide,
)
from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
from number_compiler.hashlife.behavior.reverse_bound_output import ReverseBoundOutput
from number_compiler.hashlife.execution.tile_causal import CausalTileEngine
from number_compiler.hashlife.execution.tile_causal_pair_transfer import (
    finite_pair_transfer,
)
from number_compiler.hashlife.tiles.tile_boundaries import BoundaryTileView
from number_compiler.projection.digit_terminal import DigitNormalizeBlockEffect
from number_compiler.resources.causal_types import CausalPrefix
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.reverse_add.execution.primitive_output_morphism import (
    LEFT,
    RIGHT,
    ReversePrimitiveOutputMorphism,
)
from number_compiler.sequences.reverse_add.execution.reverse_morphism_transfer import (
    ReverseMorphismTransferArena,
)
from number_compiler.sequences.reverse_add.execution.tile_pair_transfer import (
    ReverseAddFinitePairTransfer,
)
from tests.support.assertions import assert_clean_payloads
from tests.support.tile_kernel import make_tile_from_symbols, make_tile_runtime


@pytest.mark.parametrize("base", (2, 3, 10))
@pytest.mark.parametrize("side", (0, 1))
@pytest.mark.parametrize("terminal", (False, True))
@pytest.mark.parametrize("width", (3, 4, 7))
@pytest.mark.validation
def test_reverse_add_pair_transfer_uses_finite_interfaces_without_output(
    base: int,
    side: int,
    terminal: bool,
    width: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _assert_reverse_add_pair_transfer(base, side, terminal, width, monkeypatch)


@pytest.mark.parametrize(
    ("base", "side", "terminal", "width"),
    (
        (2, 0, False, 3),
        (3, 1, False, 4),
        (10, 0, True, 7),
        (10, 1, True, 3),
        (2, 1, True, 4),
    ),
)
def test_reverse_add_pair_transfer_representative_boundaries(
    base: int,
    side: int,
    terminal: bool,
    width: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _assert_reverse_add_pair_transfer(base, side, terminal, width, monkeypatch)


def _assert_reverse_add_pair_transfer(
    base: int,
    side: int,
    terminal: bool,
    width: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from tests.arithmetic.contracts.test_tile_causal_private import scan

    ledger, tiles, adapter, before, scheduler = make_tile_runtime(BaseBlockEffect(base))
    after = adapter.admit(DigitNormalizeBlockEffect(base)) if terminal else before
    action = adapter.compose(before, after)
    first, second = adapter.primitive_law(before), adapter.primitive_law(after)
    symbols = (0, base - 1, 2 * base - 2, first.blank) * 2
    producer_ports = (min(2, first.left_count - 1), min(1, first.right_count - 1))
    expected_output = scan(first, symbols[:width], producer_ports)
    incoming = min(1, (second.left_count, second.right_count)[side] - 1)
    expected = incoming
    for symbol in reversed(expected_output) if side else expected_output:
        expected = second.advance(BoundarySide(side), expected, symbol)

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("finite transfer constructed a producer boundary output")

    with make_tile_from_symbols(tiles, adapter, before, symbols) as source:
        prefix = CausalPrefix(
            action,
            side,
            producer_ports[side],
            incoming,
            BoundaryTileView(source.tile, 0, width, side),
        )
        engine = CausalTileEngine(scheduler)
        monkeypatch.setattr(engine, "output", forbidden)
        monkeypatch.setattr(scheduler, "complete_direct", forbidden)
        monkeypatch.setattr(tiles, "leaf", forbidden)
        try:
            assert (
                finite_pair_transfer(
                    engine,
                    action,
                    side,
                    prefix,
                    producer_ports[1 - side],
                    incoming,
                )
                == expected
            )
            assert ledger.counters["tile_causal_finite_pair_transfers"] == 1
            assert ledger.counters.get("completed_result_publications", 0) == 0
        finally:
            for lease in reversed(engine.lease_workspace.tiles):
                lease.close()


@pytest.mark.validation
def test_decimal_output_morphism_all_kernel_ports() -> None:
    _assert_decimal_output_morphism_matches_kernel(
        tuple(range(20)), tuple(range(43)), tuple(range(5))
    )


def test_decimal_output_morphism_matches_kernel_at_boundary_ports() -> None:
    _assert_decimal_output_morphism_matches_kernel(
        (0, 9, 10, 19), (0, 21, 42), (0, 2, 4)
    )


def _assert_decimal_output_morphism_matches_kernel(
    symbols: tuple[int, ...], left_ports: tuple[int, ...], right_ports: tuple[int, ...]
) -> None:
    _ledger, _tiles, adapter, action, _scheduler = make_tile_runtime(
        BaseBlockEffect(10)
    )
    kernel = adapter.primitive_law(action)
    arena = ReversePrimitiveOutputMorphism(adapter.bits, kernel)
    for symbol in symbols:
        function = arena.leaf(symbol)
        for left, right in product(left_ports, right_ports):
            assert adapter.bits.evaluate(
                function, {LEFT.variable: left, RIGHT.variable: right}
            ) == kernel.emit(left, symbol, right)


@pytest.mark.parametrize(("side", "width"), ((0, 3), (1, 4)))
def test_live_causal_edge_uses_morphism_before_fused_or_exact_outputs(
    monkeypatch: pytest.MonkeyPatch,
    side: int,
    width: int,
) -> None:
    _assert_live_causal_edge_uses_morphism_before_fused_or_exact_outputs(
        monkeypatch, side, width
    )


@pytest.mark.validation
@pytest.mark.parametrize(("side", "width"), ((0, 3), (0, 4), (1, 3), (1, 4)))
def test_live_causal_edge_full_side_width_grid(
    monkeypatch: pytest.MonkeyPatch,
    side: int,
    width: int,
) -> None:
    _assert_live_causal_edge_uses_morphism_before_fused_or_exact_outputs(
        monkeypatch, side, width
    )


def _assert_live_causal_edge_uses_morphism_before_fused_or_exact_outputs(
    monkeypatch: pytest.MonkeyPatch,
    side: int,
    width: int,
) -> None:
    from number_compiler.sequences.reverse_add.execution import tile_pair_transfer
    from tests.arithmetic.contracts.test_tile_causal_private import scan

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(
        BaseBlockEffect(10)
    )
    action = adapter.compose(primitive, primitive)
    law = adapter.primitive_law(primitive)
    symbols = (0, 9, 10, 19)
    ports = (31, 3)
    produced = scan(law, symbols[:width], ports)
    expected = 0
    for s in reversed(produced) if side else produced:
        expected = law.advance(BoundarySide(side), expected, s)
    with (
        make_tile_from_symbols(tiles, adapter, primitive, symbols) as source,
        tiles.mirror(source.tile) as _mirrored_source,
    ):
        prefix = CausalPrefix(
            action, side, ports[side], 0, BoundaryTileView(source.tile, 0, width, side)
        )

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("live carry edge rebuilt a fused interface or exact output")

        monkeypatch.setattr(tile_pair_transfer, "fused_interface", forbidden)
        monkeypatch.setattr(adapter, "wiring", forbidden)
        monkeypatch.setattr(adapter, "initial_ports", forbidden)
        monkeypatch.setattr(scheduler, "complete_direct", forbidden)
        monkeypatch.setattr(scheduler, "complete", forbidden)
        monkeypatch.setattr(tiles, "leaf", forbidden)
        monkeypatch.setattr(tiles, "join", forbidden)
        engine = CausalTileEngine(scheduler)
        pair_transfer = adapter.pair_transfer
        assert type(pair_transfer) is ReverseAddFinitePairTransfer
        result = pair_transfer.transfer(
            engine, action, side, prefix, ports[1 - side], 0
        )
        # Audits independently validate retained transfer metadata, including
        # wiring. Poison only execution, not the subsequent verifier.
        monkeypatch.undo()
        assert result == expected
        strategy = adapter.pair_transfer
        assert type(strategy) is ReverseAddFinitePairTransfer
        morphisms = strategy.morphism_arena
        assert morphisms is not None
        snapshot = morphisms.audit_snapshot()
        bound = snapshot.bound if side == 0 else snapshot.right_bound
        assert len(bound.container) > 0
        assert len(snapshot.sources.container) > 0
        assert ledger.counters["reverse_morphism_transfer_observations"] == (
            2 if width == 3 else 1
        )
        assert ledger.counters.get("completed_result_publications", 0) == 0
        assert_clean_payloads(ledger)


def test_morphism_budget_failure_cleans_traversal_and_stale_sources_are_rejected() -> (
    None
):
    ledger, tiles, adapter, action, _scheduler = make_tile_runtime(BaseBlockEffect(10))
    arena = ReverseMorphismTransferArena(
        tiles, adapter.bits, adapter.primitive_law(action)
    )
    with make_tile_from_symbols(tiles, adapter, action, (10, 0)) as source:
        ledger.max_cache_entries = ledger.entries
        before = ledger.snapshot()
        with pytest.raises(BlockContextBudgetExceeded):
            arena.consume(source.tile, (0, 0), 0, 0)
        assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)
        workspace = arena.audit_snapshot().workspace
        assert not workspace.frames and not workspace.values
        ledger.max_cache_entries = None
        arena.consume(source.tile, (0, 0), 0, 0)
        stale = source.tile
    with pytest.raises(ValueError, match="stale"):
        arena.consume(stale, (0, 0), 0, 0)
    arena.clear_bindings()
    snapshot = arena.audit_snapshot()
    assert not snapshot.bound.container and not snapshot.sources.container


def test_cancellation_and_carry_distinctions_survive_the_connected_projection() -> None:
    ledger, tiles, adapter, primitive, _scheduler = make_tile_runtime(
        BaseBlockEffect(10)
    )
    arena = ReverseMorphismTransferArena(
        tiles, adapter.bits, adapter.primitive_law(primitive)
    )
    with (
        make_tile_from_symbols(
            tiles, adapter, primitive, (10, 0, 0, 10, 19, 19, 19, 19)
        ) as first,
        make_tile_from_symbols(
            tiles, adapter, primitive, (10, 9, 9, 10, 19, 19, 19, 19)
        ) as second,
        make_tile_from_symbols(tiles, adapter, primitive, (4, 4)) as four,
        make_tile_from_symbols(tiles, adapter, primitive, (9, 9)) as nine,
    ):
        assert first.tile != second.tile
        assert arena.compile_bound(first.tile, (0, 0)) == arena.compile_bound(
            second.tile, (0, 0)
        )
        assert arena.compile_bound(four.tile, (0, 0)) != arena.compile_bound(
            nine.tile, (0, 0)
        )
        payload = audit_registered_payloads(ledger)
        assert (payload.forbidden_future_payloads, payload.unknown_payloads) == (0, 0)
        # An issued but incorrect carry function must not pass the independent
        # audit merely because its Python type is recognized.
        compositions = cast(
            MutableMapping[
                tuple[ReverseBoundOutput, ReverseBoundOutput], ReverseBoundOutput
            ],
            arena.audit_snapshot().compositions.container,
        )
        key = next(iter(compositions))
        original = compositions[key]
        compositions[key] = ReverseBoundOutput.leaf(10, 7)
        assert audit_registered_payloads(ledger).forbidden_future_payloads > 0
        compositions[key] = original
        arena.clear_bindings()


@pytest.mark.parametrize("symbols", [(10, 0, 0, 10)])
def test_next_carry_is_parametric_and_never_constructs_successor(
    symbols: tuple[int, ...],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _assert_next_carry_is_parametric_and_never_constructs_successor(
        symbols, monkeypatch
    )


@pytest.mark.validation
@pytest.mark.parametrize("symbols", [(10, 0, 0, 10), (10, 9, 9, 10), (9, 19, 10, 19)])
def test_next_carry_full_symbol_patterns_never_construct_successor(
    symbols: tuple[int, ...],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _assert_next_carry_is_parametric_and_never_constructs_successor(
        symbols, monkeypatch
    )


def _assert_next_carry_is_parametric_and_never_constructs_successor(
    symbols: tuple[int, ...],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _ledger, tiles, adapter, action, scheduler = make_tile_runtime(BaseBlockEffect(10))
    arena = ReverseMorphismTransferArena(
        tiles, adapter.bits, adapter.primitive_law(action)
    )
    law = adapter.primitive_law(action)
    expected: dict[tuple[int, int, int, int], int] = {}
    for left, right in product((0, 1, 10, 11, 20, 31, 41, 42), range(5)):
        forward = [left]
        for symbol in symbols:
            forward.append(law.advance(BoundarySide.LEFT, forward[-1], symbol))
        backward = [right]
        for symbol in reversed(symbols):
            backward.append(law.advance(BoundarySide.RIGHT, backward[-1], symbol))
        backward.reverse()
        output = tuple(
            law.emit(forward[i], s, backward[i + 1]) for i, s in enumerate(symbols)
        )
        for side, count in ((0, 43), (1, 5)):
            for incoming in range(count):
                state = incoming
                for value in reversed(output) if side else output:
                    state = law.advance(BoundarySide(side), state, value)
                expected[left, right, side, incoming] = state
    with make_tile_from_symbols(tiles, adapter, action, symbols) as source:

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("carry morphism constructed an exact successor")

        monkeypatch.setattr(tiles, "leaf", forbidden)
        monkeypatch.setattr(tiles, "join", forbidden)
        monkeypatch.setattr(scheduler, "complete_direct", forbidden)
        monkeypatch.setattr(scheduler, "complete", forbidden)
        for (left, right, side, incoming), result in expected.items():
            assert arena.consume(source.tile, (left, right), side, incoming) == result


def test_directional_future_consumer_drops_exact_pair_output(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry.reverse_port_functions import ReversePortCodec

    ledger, tiles, adapter, action, _scheduler = make_tile_runtime(BaseBlockEffect(10))
    arena = ReverseMorphismTransferArena(
        tiles, adapter.bits, adapter.primitive_law(action)
    )
    codec = ReversePortCodec(10)
    law = adapter.primitive_law(action)
    expected = {}
    for symbol, left, right in product(range(20), range(43), range(5)):
        output = law.emit(left, symbol, right)
        expected[symbol, left, right] = tuple(
            law.advance(BoundarySide.RIGHT, state, output) for state in range(5)
        )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("directional consumer emitted/rebound an exact future pair")

    monkeypatch.setattr(ReversePrimitiveOutputMorphism, "bind", forbidden)
    monkeypatch.setattr(type(law), "emit", forbidden)
    for symbol in range(20):
        with make_tile_from_symbols(tiles, adapter, action, (symbol,)) as source:
            for left, right in product(range(43), range(5)):
                transfer = arena.compile_right(source.tile, (left, right))
                assert (
                    tuple(
                        codec.encode_right(transfer.apply(codec.decode_right(state)))
                        for state in range(5)
                    )
                    == expected[symbol, left, right]
                )
            arena.clear_bindings()
    snapshot = arena.audit_snapshot()
    assert not snapshot.bound.container and not snapshot.compositions.container
    assert ledger.counters["reverse_morphism_directional_leaf_consumers"] == 20 * 43 * 5
    assert ledger.counters.get("reverse_morphism_leaf_bindings", 0) == 0


def test_directional_composition_merges_different_exact_edges() -> None:
    ledger, tiles, adapter, action, _scheduler = make_tile_runtime(BaseBlockEffect(10))
    arena = ReverseMorphismTransferArena(
        tiles, adapter.bits, adapter.primitive_law(action)
    )
    with (
        make_tile_from_symbols(tiles, adapter, action, (1, 1)) as first,
        make_tile_from_symbols(tiles, adapter, action, (2, 2)) as second,
    ):
        assert arena.compile_right(first.tile, (0, 0)) == arena.compile_right(
            second.tile, (0, 0)
        )
        snapshot = arena.audit_snapshot()
        assert len(snapshot.right_compositions.container) == 1
        assert not snapshot.compositions.container and not snapshot.bound.container
        assert audit_registered_payloads(ledger).forbidden_future_payloads == 0
        right_compositions = cast(
            MutableMapping[
                tuple[ReverseRightTransfer, ReverseRightTransfer],
                ReverseRightTransfer,
            ],
            snapshot.right_compositions.container,
        )
        key = next(iter(right_compositions))
        original = right_compositions[key]
        right_compositions[key] = ReverseRightTransfer.leaf(10, 10)
        assert audit_registered_payloads(ledger).forbidden_future_payloads > 0
        right_compositions[key] = original
        arena.clear_bindings()


@pytest.mark.validation
@pytest.mark.parametrize("generation", (16, 32))
def test_public_reverse_uses_completed_q19_occurrence(generation: int) -> None:
    from number_compiler.sequences.reverse_add.execution.power import (
        ReverseAddPoweredTerm,
    )
    from tests.sequences.reverse_add.support.reverse_cutover import (
        assert_q19_output_authority,
    )

    term = ReverseAddPoweredTerm(196, generation)
    expected = 196
    for _ in range(generation):
        expected += int(str(expected)[::-1])
    position = term.maximum_width // 3
    expected_digit = expected // 10**position % 10
    assert term.digit(position) == expected_digit
    workspace, occurrence = assert_q19_output_authority(term)
    assert occurrence.temporal_steps == generation
    assert occurrence.output_width == len(str(expected))

    # Repeating the same demand consumes the exact admitted projection memo;
    # it must not republish or reconstruct the completed occurrence.
    before = dict(workspace.ledger.counters)
    assert term.digit(position) == expected_digit
    after = workspace.ledger.counters
    assert (
        after.get("source_image_projection_hits", 0)
        - before.get("source_image_projection_hits", 0)
        == 1
    )

    metrics = term.metrics()
    counters = metrics.resource_work_counters
    assert (
        2 * counters.get("reverse_q19_punctured_t2_applications", 0)
        + 4 * counters.get("reverse_q19_punctured_t4_applications", 0)
        > 0
    )
    assert counters.get("reverse_q19_punctured_emitted_grammar_nodes", 0) > 0
    assert counters.get("source_image_primitive_applications", 0) == 0
    assert metrics.sequential_generation_advances == 0
    assert metrics.resource_accounting_mismatch is None
    from number_compiler.resources.metric_collection import collect_ledger_metrics

    audit = collect_ledger_metrics(workspace.ledger)
    assert audit.forbidden_future_payloads == 0
    assert audit.resource_accounting_mismatch == 0
