"""Ordered port events use the same finite cell action and ledger owner."""

from collections.abc import Callable
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.padded_h_port_events import (
    PaddedHFinalPortDemand,
    PaddedHFirstPortDemand,
    PaddedHPortEvent,
    padded_h_pair_ports,
    padded_h_port_emitter,
)
from number_compiler.arithmetic.carry.reflected_h_power import (
    normalize_h_cells,
    padded_h_cell,
    padded_h_execute_slp,
)
from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
    adjacent_cell_summary,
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
        summary = adjacent_cell_summary(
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
            return padded_h_execute_slp(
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
        assert normalize_h_cells(rebuilt) == endpoints[-1] == endpoints[0]
        with pytest.raises(ValueError, match="already fulfilled"):
            run(generation, demand)
        refused_output = LedgerSLPArena(ledger, "h-port-refused", "arithmetic")
        try:
            refused = PaddedHFirstPortDemand(refused_output)
            before_refusal = len(endpoints)
            with pytest.raises(ValueError, match="exactly one"):
                run(7, refused)
            assert refused.root is None
            assert len(endpoints) == before_refusal
        finally:
            refused_output.dispose()
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_demand_preflight_refuses_before_source_or_endpoint_work() -> None:
    ledger = ResourceLedger()
    foreign = ResourceLedger()
    scratch = ledger.register("h-port-preflight", "workspace")
    dead_scratch = ledger.register("h-port-dead-scratch", "workspace")
    ledger.mark_disposed(dead_scratch)
    used = LedgerSLPArena(ledger, "h-port-used", "arithmetic")
    wrong = LedgerSLPArena(foreign, "h-port-foreign", "arithmetic")
    closed = LedgerSLPArena(ledger, "h-port-closed", "arithmetic")
    used.terminal(7)
    closed.dispose()
    fresh = LedgerSLPArena(ledger, "h-port-fresh", "arithmetic")
    try:
        with patch(
            "number_compiler.arithmetic.carry.reflected_h_power._admit_padded_h_inlet",
            side_effect=AssertionError("source work must not start"),
        ):
            for arena in (used, wrong, closed):
                with pytest.raises((ValueError, RuntimeError)):
                    padded_h_execute_slp(
                        201,
                        3,
                        2,
                        ledger=ledger,
                        scratch_owner=scratch,
                        max_state_bits=64,
                        emit=lambda _arena, _root, _even: 0,
                        port_demand=PaddedHFirstPortDemand(arena),
                    )
            with pytest.raises(RuntimeError, match="disposed"):
                padded_h_execute_slp(
                    201,
                    3,
                    2,
                    ledger=ledger,
                    scratch_owner=dead_scratch,
                    max_state_bits=64,
                    emit=lambda _arena, _root, _even: 0,
                    port_demand=PaddedHFirstPortDemand(fresh),
                )
            with pytest.raises(ValueError, match="exactly one"):
                padded_h_execute_slp(
                    201,
                    7,
                    2,
                    ledger=ledger,
                    scratch_owner=scratch,
                    max_state_bits=64,
                    emit=lambda _arena, _root, _even: 0,
                    port_demand=PaddedHFirstPortDemand(fresh),
                )
    finally:
        fresh.dispose()
        used.dispose()
        wrong.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0
    assert foreign.nodes == foreign.entries == 0


def test_demand_failed_emission_rolls_back_its_dedicated_arena() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("h-port-rollback", "workspace")
    output = LedgerSLPArena(ledger, "h-port-rollback-output", "arithmetic")
    demand = PaddedHFirstPortDemand(output)
    try:

        def failing_emitter(
            arena: LedgerSLPArena, multiplier: int
        ) -> Callable[[int, int], int]:
            actual = padded_h_port_emitter(arena, multiplier)

            def fail_after_allocation(previous: int, current: int) -> int:
                actual(previous, current)
                raise RuntimeError("injected port emission failure")

            return fail_after_allocation

        with patch(
            "number_compiler.arithmetic.carry.padded_h_port_events.padded_h_port_emitter",
            side_effect=failing_emitter,
        ):
            with pytest.raises(RuntimeError, match="injected"):
                padded_h_execute_slp(
                    123456789,
                    3,
                    5,
                    ledger=ledger,
                    scratch_owner=scratch,
                    max_state_bits=256,
                    emit=lambda _arena, _root, _even: 0,
                    port_demand=demand,
                )
        assert demand.root is None
        assert len(output.nodes) == 1
        assert ledger.account_usage(scratch) == (0, 0)
        with pytest.raises(ValueError, match="fresh dedicated"):
            demand.preflight(ledger, scratch)
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_demand_is_withdrawn_if_issuer_retirement_fails() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("h-port-retirement", "workspace")
    output = LedgerSLPArena(ledger, "h-port-retirement-output", "arithmetic")
    demand = PaddedHFirstPortDemand(output)
    original = LedgerSLPArena.dispose

    def dispose_then_fail(arena: LedgerSLPArena) -> None:
        original(arena)
        if arena is not output:
            raise RuntimeError("injected source retirement failure")

    try:
        with patch.object(LedgerSLPArena, "dispose", dispose_then_fail):
            with pytest.raises(RuntimeError, match="retirement failure"):
                padded_h_execute_slp(
                    123456789,
                    3,
                    2,
                    ledger=ledger,
                    scratch_owner=scratch,
                    max_state_bits=256,
                    emit=lambda _arena, _root, _even: 0,
                    port_demand=demand,
                )
        assert demand.root is None
        assert len(output.nodes) == 1
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("multiplier", "generation", "spans"), ((2, 7, (2, 1)), (5, 13, (4, 1, 1)))
)
def test_final_port_demand_uses_last_issued_predecessor_once(
    multiplier: int, generation: int, spans: tuple[int, ...]
) -> None:
    from typing import cast

    from number_compiler.arithmetic.automata.temporal_cone import CarrySpacetimePower
    from number_compiler.arithmetic.carry import reflected_h_power
    from tests.support.private_attributes import private_test_attribute

    issue = cast(
        Callable[[tuple[int, ...], int, int], tuple[tuple[int, ...], int]],
        private_test_attribute(reflected_h_power, "_padded_h_inlet"),
    )
    ledger = ResourceLedger()
    scratch = ledger.register("final-h-port", "workspace")
    output = LedgerSLPArena(ledger, "final-h-port-output", "arithmetic")
    demand = PaddedHFinalPortDemand(output)
    endpoints: list[tuple[int, ...]] = []
    scheduled: list[int] = []
    transitions = 0
    previous_advance = CarrySpacetimePower.advance_blocks_slp
    previous_kernel = reflected_h_power.padded_h_kernel

    def advance(
        bank: CarrySpacetimePower, arena: LedgerSLPArena, root: int, span: int
    ) -> int:
        scheduled.append(span)
        return previous_advance(bank, arena, root, span)

    def kernel(factor: int) -> Callable[[int, int], int]:
        actual = previous_kernel(factor)

        def step(left: int, right: int) -> int:
            nonlocal transitions
            transitions += 1
            return actual(left, right)

        return step

    def emit(arena: LedgerSLPArena, root: int, _even: bool) -> int:
        endpoints.append(arena.materialize(root))
        return arena.nodes[root].length

    def run(request: PaddedHFirstPortDemand | None) -> int:
        return padded_h_execute_slp(
            123456789,
            generation,
            multiplier,
            ledger=ledger,
            scratch_owner=scratch,
            max_state_bits=512,
            emit=emit,
            port_demand=request,
        )

    try:
        expected_endpoint = run(None)
        before = ledger.counters.get("reflected_h_primitive_transitions", 0)
        with (
            patch.object(CarrySpacetimePower, "advance_blocks_slp", advance),
            patch.object(reflected_h_power, "padded_h_kernel", kernel),
        ):
            assert run(demand) == expected_endpoint
        assert endpoints[0] == endpoints[1]
        assert tuple(scheduled) == spans
        assert transitions > 0
        assert (
            ledger.counters["reflected_h_primitive_transitions"] - before == transitions
        )
        digits = tuple(map(int, reversed("123456789")))
        source, steps = issue(digits, generation, multiplier)
        row = normalize_h_cells(source)
        for _ in range(steps - 1):
            row = normalize_h_cells(
                tuple(
                    padded_h_cell(left, right, multiplier)
                    for left, right in zip((0, *row), (*row, 0), strict=True)
                )
            )
        expected = tuple(
            event.token()
            for left, right in zip((0, *row), (*row, 0), strict=True)
            for event in padded_h_pair_ports(left, right, multiplier)
        )
        physical_endpoint = normalize_h_cells(
            tuple(
                padded_h_cell(left, right, multiplier)
                for left, right in zip((0, *row), (*row, 0), strict=True)
            )
        )
        assert endpoints[1] == physical_endpoint
        assert demand.root is not None
        assert output.nodes[demand.root].length == len(expected)
        # Read the ordered, translated left, interior and right seam positions.
        for index in (
            0,
            1,
            2,
            len(expected) // 2,
            len(expected) - 2,
            len(expected) - 1,
        ):
            assert symbol_at(output, demand.root, index) == expected[index]
        with pytest.raises(IndexError):
            symbol_at(output, demand.root, len(expected))
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_final_port_refuses_unaligned_crop_before_publication() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("unaligned-h-port", "workspace")
    output = LedgerSLPArena(ledger, "unaligned-h-output", "arithmetic")
    demand = PaddedHFinalPortDemand(output)
    try:
        with pytest.raises(ValueError, match="not physically aligned"):
            padded_h_execute_slp(
                123456789,
                9,
                2,
                ledger=ledger,
                scratch_owner=scratch,
                max_state_bits=512,
                emit=lambda _arena, _root, _even: pytest.fail(
                    "unaligned endpoint published"
                ),
                port_demand=demand,
            )
        assert demand.root is None and len(output.nodes) == 1
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_final_port_caps_refuse_before_source_acquisition() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("final-h-cap", "workspace")
    output = LedgerSLPArena(ledger, "final-h-cap-output", "arithmetic")
    demand = PaddedHFinalPortDemand(output)
    try:
        with patch(
            "number_compiler.arithmetic.carry.reflected_h_power._admit_padded_h_inlet",
            side_effect=AssertionError("source work must not start"),
        ):
            with pytest.raises(RuntimeError, match="state-bit budget"):
                padded_h_execute_slp(
                    201,
                    7,
                    2,
                    ledger=ledger,
                    scratch_owner=scratch,
                    max_state_bits=2,
                    emit=lambda _arena, _root, _even: 0,
                    port_demand=demand,
                )
        assert demand.root is None and len(output.nodes) == 1
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        output.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_final_port_receiver_is_called_only_by_the_issuing_query() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("issued-h-port", "workspace")
    output = LedgerSLPArena(ledger, "issued-h-output", "arithmetic")
    arbitrary = LedgerSLPArena(ledger, "issued-h-arbitrary", "arithmetic")
    diagnostic_output = LedgerSLPArena(ledger, "issued-h-diagnostic", "arithmetic")
    demand = PaddedHFinalPortDemand(output)
    seen: list[tuple[int, ...]] = []
    query = (123456789, 13, 5, 512)

    def receive(
        issued_query: tuple[int, int, int, int], arena: LedgerSLPArena, root: int
    ) -> None:
        if issued_query != query or arena is not output or root != demand.root:
            raise ValueError("issued port query mismatch")
        seen.append(arena.materialize(root))

    try:
        # A diagnostic capture on an unrelated arena cannot call the receiver.
        fake = PaddedHFinalPortDemand(diagnostic_output)
        fake.capture(arbitrary, arbitrary.terminal(91), 5, ledger, owner)
        assert not seen
        with pytest.raises(ValueError, match="typed port demand"):
            padded_h_execute_slp(
                123456789,
                13,
                5,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                emit=lambda _a, _r, _e: 0,
                on_issued_ports=receive,
            )
        assert not seen
        padded_h_execute_slp(
            123456789,
            13,
            5,
            ledger=ledger,
            scratch_owner=owner,
            max_state_bits=512,
            emit=lambda _a, _r, _e: 0,
            port_demand=demand,
            on_issued_ports=receive,
        )
        assert len(seen) == 1 and demand.root is not None
        assert fake.root is not None
        assert seen[0] == output.materialize(demand.root)
        assert seen[0] != diagnostic_output.materialize(fake.root)
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        diagnostic_output.dispose()
        arbitrary.dispose()
        output.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("mismatch", ("query", "arena", "root"))
def test_final_port_receiver_rejects_changed_query_and_withdraws_result(
    mismatch: str,
) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("issued-h-refusal", "workspace")
    output = LedgerSLPArena(ledger, "issued-h-refusal-output", "arithmetic")
    foreign = LedgerSLPArena(ledger, "issued-h-refusal-foreign", "arithmetic")
    demand = PaddedHFinalPortDemand(output)

    def receive(
        query: tuple[int, int, int, int], arena: LedgerSLPArena, root: int
    ) -> None:
        if (
            query != (123456789, 12 if mismatch == "query" else 13, 5, 512)
            or arena is not (foreign if mismatch == "arena" else output)
            or root != (foreign.empty_id if mismatch == "root" else demand.root)
        ):
            raise ValueError("issued port query mismatch")

    try:
        with pytest.raises(ValueError, match="query mismatch"):
            padded_h_execute_slp(
                123456789,
                13,
                5,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                emit=lambda _a, _r, _e: 0,
                port_demand=demand,
                on_issued_ports=receive,
            )
        assert demand.root is None and len(output.nodes) == 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        foreign.dispose()
        output.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0
