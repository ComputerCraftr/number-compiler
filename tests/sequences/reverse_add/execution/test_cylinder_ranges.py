"""Parametric geometry and source-bound interval ports, not temporal NF."""

from itertools import product
from typing import Never

import pytest

from number_compiler.arithmetic.carry.carry_monoid import CarryFn, apply_carry_fn
from number_compiler.arithmetic.contracts.cylinder_chart import (
    CylinderChart,
    right_dyadic_blocks,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.carry_boundary.source_ports import (
    SourceCarryPorts,
)
from tests.sequences.reverse_add.support.reverse_source_ports import (
    pair_sums,
    source_from_value,
    successor_digits,
)


def test_chart_fusion_and_interval_images_in_one_guard_environment() -> None:
    charts = (
        CylinderChart(),
        CylinderChart(-1, -1, 1, 1),
        CylinderChart(1, 3, -1, 2),
        CylinderChart(-1, 8, 0, -1),
    )
    for a, b, extent, growth in product(charts, charts, (0, 3, 10), (0, 1, 2)):
        fused = a.then(b)
        for i in range(-3, 12):
            assert fused.slope * i + fused.shift(extent, growth) == (
                b.slope * (a.slope * i + a.shift(extent, growth))
                + b.shift(extent, growth)
            )
        low, high = fused.image(-3, 12, extent, growth)
        assert set(range(low, high)) == {
            fused.slope * i + fused.shift(extent, growth) for i in range(-3, 12)
        }
    reflection = CylinderChart(-1, -1, 1, 1)
    assert reflection.then(reflection) == CylinderChart()
    assert reflection.image(3, 3, 10, 1)[0] == reflection.image(3, 3, 10, 1)[1]
    for a, b, c in product(charts, repeat=3):
        assert a.then(b).then(c) == a.then(b.then(c))


def test_dyadic_restriction_cover_is_exact_aligned_and_bounded() -> None:
    for start in range(64):
        for stop in range(start, 65):
            blocks = tuple(right_dyadic_blocks(start, stop))
            end = stop
            for position, span in blocks:
                assert span > 0 and span & (span - 1) == 0
                assert position % span == 0
                assert position + span == end
                end = position
            assert end == start
            assert len(blocks) <= 2 * stop.bit_length()
    # This must visit fragments, not enumerate coordinates or allocate a field.
    blocks = tuple(right_dyadic_blocks(17, (1 << 512) - 19))
    assert len(blocks) <= 1024


@pytest.mark.parametrize("seed", (0, 1, 19, 89, 196, 1001, 12003))
def test_both_layers_oriented_ranges_match_independent_literal_folds(seed: int) -> None:
    source = source_from_value(seed, 10)
    ports = SourceCarryPorts(source, ResourceLedger())
    for layer, digits in ((1, source.digits), (2, successor_digits(source.digits, 10))):
        pairs = pair_sums(digits)
        extent = len(pairs)
        for start in range(extent + 1):
            for stop in range(start, extent + 1):
                for reverse in (False, True):
                    chart = (
                        CylinderChart(-1, extent - 1) if reverse else CylinderChart()
                    )
                    actual = ports.range_transfer(layer, start, stop, chart)
                    positions = range(start, stop)
                    for incoming in (0, 1):
                        expected = incoming
                        for i in positions:
                            j = extent - 1 - i if reverse else i
                            expected = int(pairs[j] + expected >= 10)
                        assert apply_carry_fn(actual, incoming) == expected
        # Growth stays a chart parameter; it is not an eagerly split source tree.
        reflected = CylinderChart(-1, -1, 1, 1)
        assert ports.range_transfer(layer, 0, extent, reflected) == (
            ports.range_transfer(layer, 0, extent)
        )
    ports.dispose()


def test_translated_reflected_subrange_preserves_orientation() -> None:
    ports = SourceCarryPorts(source_from_value(4590, 10), ResourceLedger())
    # Pair field (4,14,14,4): forward [0,2) resets to 1; its reverse resets to 0.
    assert ports.range_transfer(1, 0, 2) is CarryFn.CONST1
    assert ports.range_transfer(1, 0, 2, CylinderChart(-1, 1)) is CarryFn.CONST0
    assert ports.range_transfer(1, -2, 0, CylinderChart(1, 2)) is CarryFn.CONST1


def test_whole_admitted_child_and_reflection_reuse_its_summary(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = source_from_value(int("4" * 256 + "5" * 256), 10)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    assert ports.range_transfer(1, 0, 512) is CarryFn.ID
    before = ledger.snapshot()

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("an admitted whole interval descended into source points")

    monkeypatch.setattr(SourceCarryPorts, "_raw_first_pair", forbidden)
    assert ports.range_transfer(1, 0, 512) is CarryFn.ID
    assert ports.range_transfer(1, 0, 512, CylinderChart(-1, -1, 1)) is CarryFn.ID
    assert ports.range_transfer(1, 128, 384) is CarryFn.ID
    assert (
        ledger.counters["reverse_source_ports_postorder_frames"]
        == (before.counters["reverse_source_ports_postorder_frames"])
    )
    assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)


def test_ranges_reject_invalid_geometry_and_unadmitted_time_before_source_work() -> (
    None
):
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(196, 10), ledger)
    before = ledger.counters.get("reverse_source_ports_source_reads", 0)
    with pytest.raises(ValueError, match="layers"):
        ports.range_transfer(4, 0, 1)
    with pytest.raises(ValueError, match="reversed"):
        ports.range_transfer(2, 2, 1)
    with pytest.raises(TypeError, match="exact integers"):
        ports.range_transfer(2, False, 1)
    with pytest.raises(IndexError):
        ports.range_transfer(1, 0, 4)
    assert ledger.counters.get("reverse_source_ports_source_reads", 0) == before
    assert ports.range_transfer(1, 1, 1) is CarryFn.ID
    ports.dispose()
    with pytest.raises(ValueError, match="disposed"):
        ports.range_transfer(1, 0, 1)


def test_source_issued_local_cut_matches_exhaustive_finite_successors() -> None:
    for base in (2, 3, 10):
        for value in range(1, 96):
            source = source_from_value(value, base)
            ledger = ResourceLedger()
            ports = SourceCarryPorts(source, ledger)
            try:
                expected = pair_sums(successor_digits(source.digits, base))
                assert len(expected) == ports.width + ports.terminal
                for position, digit in enumerate(expected):
                    assert ports.second_pair(position) == digit
                with pytest.raises(ValueError, match="foreign"):
                    ports.check_source(source_from_value(value, base))
            finally:
                ports.dispose()
                assert ledger.nodes == ledger.entries == 0


def test_local_cut_requires_both_resets_and_birth_predecessor() -> None:
    # At 271's sixth physical tick the birth moves high position 11 to cut 2;
    # using the unshifted position 10 changes the pair from zero to one.
    for value, expected_delta in ((4617, 1), (271, 5)):
        ledger = ResourceLedger()
        ports = SourceCarryPorts(source_from_value(value, 2), ledger)
        try:
            assert ports.terminal == 1
            before_carries = ledger.counters.get(
                "reverse_source_ports_layer_1_carry_queries", 0
            )
            before_reads = ledger.counters.get("reverse_source_ports_source_reads", 0)
            result = ports.second_pair(2)
            assert result == pair_sums(successor_digits(ports.source.digits, 2))[2]
            assert (
                ledger.counters["reverse_source_ports_layer_1_carry_queries"]
                - before_carries
                == expected_delta
            )
            if value == 4617:
                assert result == 0
                assert (
                    ledger.counters["reverse_source_ports_source_reads"] - before_reads
                    == 4
                )
                successor = successor_digits(ports.source.digits, 2)
                assert successor[2] + successor[10] == 1
                assert successor[2] + successor[11] == 0
        finally:
            ports.dispose()
            assert ledger.nodes == ledger.entries == 0


def test_local_cut_supplies_both_orientations_of_an_issued_window() -> None:
    for value, expected, carry_queries in (
        (4617, CarryFn.CONST0, 1),
        (271, CarryFn.ID, 5),
    ):
        for reflected in (False, True):
            ledger = ResourceLedger()
            ports = SourceCarryPorts(source_from_value(value, 2), ledger)
            try:
                assert ports.terminal == 1
                extent = ports.width + 1
                before = dict(ledger.counters)
                chart = CylinderChart(-1, extent - 1) if reflected else CylinderChart()
                start = extent - 3 if reflected else 2
                actual = ports.range_transfer(2, start, start + 1, chart)
                assert actual is expected
                assert (
                    ledger.counters["reverse_source_ports_layer_1_carry_queries"]
                    - before.get("reverse_source_ports_layer_1_carry_queries", 0)
                    == carry_queries
                )
                if value == 4617:
                    assert (
                        ledger.counters["reverse_source_ports_source_reads"]
                        - before.get("reverse_source_ports_source_reads", 0)
                        == 4
                    )
                pairs = pair_sums(successor_digits(ports.source.digits, 2))
                for incoming in (0, 1):
                    assert apply_carry_fn(actual, incoming) == int(
                        pairs[2] + incoming >= 2
                    )
                assert ports.range_transfer(2, start, start + 1, chart) is actual
            finally:
                ports.dispose()
                assert ledger.nodes == ledger.entries == 0


def test_unresolved_low_inlet_stops_before_high_port_acquisition() -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(271, 2), ledger)
    try:
        assert ports.terminal == 1
        before = ledger.counters.get("reverse_source_ports_source_reads", 0)
        assert ports.second_pair(2) == 1
        # The point consumer retains its existing source-read ceiling: one
        # local pair is tried before its original exact-prefix fallback.
        assert ledger.counters["reverse_source_ports_source_reads"] - before <= 20
    finally:
        ports.dispose()
        assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    "value,birth,baseline_reads,reused_reads", ((32, 0, 4, 2), (4617, 1, 8, 4))
)
def test_prefix_reuses_both_exact_reset_rails(
    value: int,
    birth: int,
    baseline_reads: int,
    reused_reads: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from tests.sequences.reverse_add.support.reverse_source_ports import carry_scan

    def miss(*_args: object) -> None:
        return None

    seen: list[int] = []
    for enabled in (False, True):
        ledger = ResourceLedger()
        ports = SourceCarryPorts(source_from_value(value, 2), ledger)
        try:
            assert ports.terminal == birth
            ports.range_transfer(1, 1, 2)
            ports.range_transfer(1, 2 if birth else 3, 3 if birth else 4)
            before = ledger.counters.get("reverse_source_ports_source_reads", 0)
            with monkeypatch.context() as patch:
                if not enabled:
                    patch.setattr(
                        SourceCarryPorts,
                        "_cached_local_second_pair",
                        miss,
                    )
                carry = ports.second_carry(3)
            literal = carry_scan(
                pair_sums(successor_digits(ports.source.digits, 2)), 2
            )[3]
            assert carry == literal
            seen.append(
                ledger.counters.get("reverse_source_ports_source_reads", 0) - before
            )
        finally:
            ports.dispose()
            assert ledger.nodes == ledger.entries == 0
    assert seen == [baseline_reads, reused_reads]
