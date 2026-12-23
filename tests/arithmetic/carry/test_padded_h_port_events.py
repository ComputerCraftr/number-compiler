"""Ordered port events use the same finite cell action and ledger owner."""

from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.padded_h_port_events import (
    PaddedHFirstPortDemand,
    PaddedHPortEvent,
    padded_h_pair_ports,
    padded_h_port_emitter,
)
from number_compiler.arithmetic.carry.reflected_h_power import (
    _adjacent_cell_summary,
    _normalize,
    _padded_h_execute_slp,
    padded_h_cell,
)
from number_compiler.resources.ledger import ResourceLedger


@pytest.mark.parametrize("multiplier", [2, 5])
def test_port_outputs_and_complements_match_every_cell(multiplier: int) -> None:
    divisor = 10 // multiplier
    for previous in range(100):
        for current in range(100):
            first, second = padded_h_pair_ports(previous, current, multiplier)
            assert (multiplier * first.r2 + first.c2) + 10 * (
                multiplier * second.r2 + second.c2
            ) == padded_h_cell(previous, current, multiplier)
            complement = padded_h_pair_ports(99 - previous, 99 - current, multiplier)
            for actual, transformed in zip((first, second), complement, strict=True):
                assert PaddedHPortEvent.from_token(actual.token()) == actual
                assert transformed.c1 == multiplier - 1 - actual.c1
                assert transformed.c2 == multiplier - 1 - actual.c2
                assert transformed.r1 == divisor - 1 - actual.r1
                assert transformed.r2 == divisor - 1 - actual.r2


@pytest.mark.parametrize("multiplier", [2, 5])
def test_ordered_slp_receiver_keeps_repeats_and_fringe(multiplier: int) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("padded-port-scratch", "workspace")
    source = LedgerSLPArena(ledger, "padded-port-source", "arithmetic")
    output = LedgerSLPArena(ledger, "padded-port-output", "arithmetic")
    try:
        motif = (7, 23, 41)
        copies = 10**9
        root = source.repeat(source.word(motif), copies)
        summary = _adjacent_cell_summary(
            source,
            root,
            padded_h_port_emitter(output, multiplier),
            output,
            ledger,
            scratch,
        )
        assert (summary.first, summary.last) == (motif[0], motif[-1])
        assert output.nodes[summary.internal].length == 2 * (3 * copies - 1)
        expected = padded_h_pair_ports(7, 23, multiplier)
        assert tuple(symbol_at(output, summary.internal, i) for i in (0, 1)) == tuple(
            event.token() for event in expected
        )
        final = padded_h_pair_ports(23, 41, multiplier)
        length = output.nodes[summary.internal].length
        assert tuple(
            symbol_at(output, summary.internal, i) for i in (length - 2, length - 1)
        ) == tuple(event.token() for event in final)
        assert len(output.nodes) < 50
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        output.dispose()
        source.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_port_input_checks_and_five_high_plane() -> None:
    first, _ = padded_h_pair_ports(99, 99, 5)
    assert first.c1 == 4 and first.c2 == 4
    with pytest.raises(ValueError):
        padded_h_pair_ports(True, 0, 2)
    with pytest.raises(ValueError):
        padded_h_pair_ports(0, 100, 5)
    with pytest.raises(ValueError):
        padded_h_pair_ports(0, 0, 3)
    with pytest.raises(ValueError):
        PaddedHPortEvent.from_token(True)
    with pytest.raises(ValueError):
        PaddedHPortEvent(5, 0, 0, 0).token()


@pytest.mark.parametrize(
    ("multiplier", "generation", "source"),
    [
        (2, 3, (21, 43, 65, 87, 9)),
        (2, 4, (21, 43, 65, 87, 9)),
        (5, 3, (21, 43, 65, 87, 9)),
        (5, 4, (94, 83, 72, 61, 50)),
    ],
)
def test_typed_demand_uses_admitted_h_source_and_both_seams(
    multiplier: int, generation: int, source: tuple[int, ...]
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("h-port-demand-scratch", "workspace")
    output = LedgerSLPArena(ledger, "h-port-demand-output", "arithmetic")
    demand = PaddedHFirstPortDemand(output)
    try:
        endpoints: list[tuple[int, ...]] = []

        def endpoint_length(arena: LedgerSLPArena, root: int, _even: bool) -> int:
            endpoints.append(arena.materialize(root))
            return arena.nodes[root].length

        def run(generation: int, request: PaddedHFirstPortDemand | None) -> int:
            return _padded_h_execute_slp(
                123456789,
                generation,
                multiplier,
                ledger=ledger,
                scratch_owner=scratch,
                max_state_bits=256,
                emit=endpoint_length,
                port_demand=request,
            )

        with patch.object(
            PaddedHFirstPortDemand,
            "capture",
            side_effect=AssertionError("unexpected port work"),
        ):
            expected_result = run(generation, None)
        assert run(generation, demand) == expected_result
        assert demand.root is not None
        actual = output.materialize(demand.root)
        pairs = tuple(zip((0, *source), (*source, 0), strict=True))
        expected = tuple(
            event.token()
            for left, right in pairs
            for event in padded_h_pair_ports(left, right, multiplier)
        )
        assert actual == expected
        events = tuple(PaddedHPortEvent.from_token(token) for token in actual)
        rebuilt = tuple(
            multiplier * events[i].r2
            + events[i].c2
            + 10 * (multiplier * events[i + 1].r2 + events[i + 1].c2)
            for i in range(0, len(events), 2)
        )
        assert _normalize(rebuilt) == endpoints[-1] == endpoints[0]
        with pytest.raises(ValueError, match="already fulfilled"):
            run(generation, demand)
        refused = PaddedHFirstPortDemand(output)
        before_refusal = len(endpoints)
        with pytest.raises(ValueError, match="exactly one"):
            run(7, refused)
        assert refused.root is None
        assert len(endpoints) == before_refusal
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0
