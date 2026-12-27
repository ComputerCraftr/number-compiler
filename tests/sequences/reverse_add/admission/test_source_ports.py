"""Focused checks for lazy source-derived spatial carry ports."""

from __future__ import annotations

from collections.abc import Callable
from itertools import pairwise
from typing import cast

import pytest

from number_compiler.arithmetic.carry.carry_monoid import CarryFn
from number_compiler.arithmetic.contracts.block_effect import (
    BlockContextBudgetExceeded,
)
from number_compiler.arithmetic.contracts.scoped_handles import ExactSource
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.sequences.reverse_add.carry_boundary.source_ports import (
    SourceCarryPorts,
)
from tests.sequences.reverse_add.support.reverse_source_ports import (
    carry_scan,
    pair_sums,
    source_from_value,
    successor_digits,
)
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize("after_apply", (False, True))
@pytest.mark.parametrize("during_reserve", (False, True))
def test_carry_stream_failure_reconciles_its_own_reservation(
    after_apply: bool, during_reserve: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(12345678, 10), ledger)
    owner = ports.audit_snapshot().workspace_owner
    operation = "reserve" if during_reserve else "release"
    original = getattr(ledger, operation)
    failed = False

    def injected(target: int, entries: int = 0, nodes: int = 0) -> None:
        nonlocal failed
        if target == owner and nodes and not failed:
            failed = True
            if after_apply:
                original(target, entries, nodes)
            raise RuntimeError("injected stream accounting failure")
        original(target, entries, nodes)

    with monkeypatch.context() as patch:
        patch.setattr(ledger, operation, injected)
        with pytest.raises(RuntimeError, match="injected stream accounting failure"):
            next(ports.iter_first_ports())
    assert failed
    ports.dispose()
    assert ledger.account_usage(owner) == (0, 0)


def test_two_carry_streams_keep_independent_reservations() -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(12345678, 10), ledger)
    forward = ports.iter_first_ports()
    backward = ports.iter_first_ports(reflected=True)
    next(forward)
    next(backward)
    with pytest.raises(RuntimeError, match="active streams"):
        ports.dispose()
    forward.close()
    assert tuple(backward)
    backward.close()
    owner = ports.audit_snapshot().workspace_owner
    ports.dispose()
    assert ledger.account_usage(owner) == (0, 0)


def test_stream_cleanup_failure_can_be_retried_by_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(12345678, 10), ledger)
    owner = ports.audit_snapshot().workspace_owner
    stream = ports.iter_first_ports()
    next(stream)
    release = ledger.release

    def fail(target: int, entries: int = 0, nodes: int = 0) -> None:
        if target == owner and nodes:
            raise RuntimeError("persistent cleanup failure")
        release(target, entries, nodes)

    with monkeypatch.context() as patch:
        patch.setattr(ledger, "release", fail)
        with pytest.raises(RuntimeError, match="persistent cleanup failure"):
            stream.close()
        with pytest.raises(RuntimeError, match="persistent cleanup failure"):
            ports.dispose()
    with pytest.raises(RuntimeError, match="cleanup must finish"):
        ports.carry(0)
    ports.dispose()
    assert ledger.account_usage(owner) == (0, 0)


def test_neutral_source_ports_do_not_make_the_successor_a_temporal_identity() -> None:
    ports = SourceCarryPorts(source_from_value(18, 10), ResourceLedger())
    assert ports.range_transfer(1, 0, 2) is CarryFn.ID
    # 18 -> 99: the original neutral pair coefficients (9,9) become (18,18).
    assert ports.range_transfer(2, 0, 2) is CarryFn.CONST1
    assert ports.range_transfer(1, 0, 2) is CarryFn.ID
    ports.dispose()


@pytest.mark.parametrize(
    ("value", "base"),
    ((0, 2), (1, 2), (11, 2), (5, 3), (41, 3), (41, 4), (99, 10), (196, 10)),
)
def test_first_and_second_ports_match_literal_carry_scans(
    value: int, base: int
) -> None:
    source = source_from_value(value, base)
    first_pairs = pair_sums(source.digits)
    first_carries = carry_scan(first_pairs, base)
    first_output = successor_digits(source.digits, base)
    second_pairs = pair_sums(first_output)
    second_carries = carry_scan(second_pairs, base)
    ports = SourceCarryPorts(source, ResourceLedger())
    assert tuple(ports.pair(i) for i in range(ports.width)) == first_pairs
    assert tuple(ports.carry(i) for i in range(ports.width + 1)) == first_carries
    assert ports.terminal == first_carries[-1]
    assert tuple(ports.second_pair(i) for i in range(len(second_pairs))) == second_pairs
    assert (
        tuple(ports.second_carry(i) for i in range(len(second_pairs) + 1))
        == second_carries
    )
    assert ports.second_width() == len(successor_digits(first_output, base))


def test_interval_cache_is_lazy_and_retains_only_carry_actions() -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(196, 10), ledger)
    account = next(
        item
        for item in ledger.inventory()
        if item.role == "reverse_source_carry_interval"
    )
    assert account.entries == account.nodes == 0
    assert ports.carry(2) == 1
    account = next(
        item
        for item in ledger.inventory()
        if item.role == "reverse_source_carry_interval"
    )
    assert account.entries == account.nodes > 0
    assert all(
        type(value).__name__ == "CarryFn"
        for value in ports.audit_snapshot().cache.payload_view.values()
    )


@pytest.mark.parametrize(
    ("low", "high", "terminal"),
    ((8, 0, 0), (9, 9, 1)),
)
def test_cold_terminal_stops_at_decisive_outer_pair(
    low: int, high: int, terminal: int
) -> None:
    digits = (low,) + (4,) * 63 + (5,) * 63 + (high,)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource(digits, 10, orbit="reverse-add"), ledger)
    assert ports.terminal == terminal
    assert ledger.counters["reverse_source_pullback_pair_reads"] <= 5


def test_ports_never_normalize_or_emit_output_digits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.arithmetic.formula.skew_residue_laws as skew
    import number_compiler.sequences.reverse_add.admission.source_images as images

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("carry ports entered output normalization")

    monkeypatch.setattr(skew, "skew_normalized_digit", forbidden)
    monkeypatch.setattr(images.ReverseSourceImageAdapter, "normalize_pair", forbidden)
    monkeypatch.setattr(
        images.ReverseSourceImageAdapter, "iter_primitive_digits", forbidden
    )
    ports = SourceCarryPorts(source_from_value(196, 10), ResourceLedger())
    assert ports.terminal == 0
    assert ports.second_width() == 4


def test_all_point_prefix_queries_have_bounded_spatial_cache() -> None:
    source = source_from_value(int("4" * 128 + "5" * 128), 10)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    for boundary in range(ports.width + 1):
        ports.carry(boundary)
    first_width = ports.width + ports.terminal
    for boundary in range(first_width + 1):
        ports.second_carry(boundary)
    account = next(
        item
        for item in ledger.inventory()
        if item.role == "reverse_source_carry_interval"
    )
    assert account.entries < 8 * ports.width
    assert ledger.counters["reverse_source_ports_prefix_blocks"] < (
        4 * ports.width * ports.width.bit_length()
    )
    assert ledger.counters["reverse_source_pullback_predecessor_search"] == 0


def test_source_binding_is_exact_and_disposal_releases_cache() -> None:
    source = source_from_value(196, 10)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    ports.check_source(source)
    with pytest.raises(ValueError, match="foreign"):
        ports.check_source(source_from_value(196, 10))
    ports.second_width()
    ports.dispose()
    assert ledger.entries == ledger.nodes == 0
    with pytest.raises(ValueError, match="disposed"):
        ports.carry(0)


def test_same_ledger_cache_substitution_is_rejected() -> None:
    source = source_from_value(196, 10)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    original = ports.audit_snapshot().cache_identity
    owner = ledger.register("foreign-source-port-cache", "test_foreign_cache")
    foreign: OwnedMemo[tuple[int, int, int], object] = OwnedMemo(ledger, owner)
    object.__setattr__(ports, "_cache", foreign)
    with pytest.raises(ValueError, match="altered"):
        ports.check_source(source)
    object.__setattr__(ports, "_cache", original)
    foreign.dispose()
    ports.dispose()


def test_failed_interval_publication_rolls_back_query_entries() -> None:
    ledger = ResourceLedger(max_nodes=2)
    ports = SourceCarryPorts(source_from_value(12345678, 10), ledger)
    with pytest.raises(BlockContextBudgetExceeded):
        _ = ports.terminal
    assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize("seed", [0, 1, 18, 99, 196, 909, 1041, 1051, 1593])
def test_decimal_thresholds_use_output_crt_without_next_pair_reconstruction(
    seed: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("threshold consumer reconstructed the next pair")

    source = source_from_value(seed, 10)
    first = successor_digits(source.digits, 10)
    expected = carry_scan(pair_sums(first), 10)
    ports = SourceCarryPorts(source, ResourceLedger())
    monkeypatch.setattr(SourceCarryPorts, "_raw_second_pair", forbidden)
    assert tuple(ports.second_carry(i) for i in range(len(first) + 1)) == expected
    assert ports.second_width() == len(first) + expected[-1]
    # A second demand reuses the same admitted interval summaries.
    assert tuple(ports.second_carry(i) for i in range(len(first) + 1)) == expected
    ports.dispose()


@pytest.mark.parametrize(
    "value,base", [(0, 2), (27, 2), (41, 3), (18, 10), (196, 10), (1593, 10)]
)
def test_regional_carry_stream_matches_forward_scan_in_both_coordinate_orders(
    value: int,
    base: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = source_from_value(value, base)
    expected = carry_scan(pair_sums(source.digits), base)
    ports = SourceCarryPorts(source, ResourceLedger())

    def forbidden(*_args: object) -> int:
        raise AssertionError("stream reopened a point prefix")

    monkeypatch.setattr(SourceCarryPorts, "_first_prefix", forbidden)
    pairs = tuple(pairwise(expected))
    assert tuple(ports.iter_first_ports()) == pairs
    assert tuple(ports.iter_first_ports(reflected=True)) == pairs[::-1]
    ports.dispose()


def test_regional_carry_stream_releases_partial_traversal_stack() -> None:
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source_from_value(int("45" * 64), 10), ledger)
    stream = ports.iter_first_ports(reflected=True)
    next(stream)
    stream.close()
    account = next(
        item
        for item in ledger.inventory()
        if item.role == "reverse_source_carry_workspace"
    )
    assert account.nodes == 0
    ports.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("value", [18, 196, 909, 1041, 1051, 1593])
def test_second_pair_stream_uses_one_growth_prefix_only(
    value: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = source_from_value(value, 10)
    ports = SourceCarryPorts(source, ResourceLedger())
    original = cast(
        Callable[[SourceCarryPorts, int], int],
        private_test_attribute(SourceCarryPorts, "_first_prefix"),
    )
    calls = 0

    def single_growth(self: SourceCarryPorts, boundary: int) -> int:
        nonlocal calls
        calls += 1
        assert calls == 1 and boundary == ports.width
        return original(self, boundary)

    monkeypatch.setattr(SourceCarryPorts, "_first_prefix", single_growth)
    assert tuple(ports.iter_second_pairs()) == pair_sums(
        successor_digits(source.digits, 10)
    )
    assert calls == 1
    ports.dispose()


def test_neutral_region_stream_propagates_identity_without_ancestor_search() -> None:
    width = 1024
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource((4,) * 512 + (5,) * 512, 10), ledger)
    assert ports.terminal == 0
    before = dict(ledger.counters)
    assert tuple(ports.iter_first_ports()) == ((0, 0),) * width
    assert tuple(ports.iter_first_ports(reflected=True)) == ((0, 0),) * width
    for counter in (
        "reverse_source_ports_identity_ancestor_probes",
        "reverse_source_pullback_pair_reads",
        "reverse_source_ports_prefix_blocks",
        "reverse_source_ports_layer_1_carry_queries",
    ):
        assert ledger.counters.get(counter, 0) == before.get(counter, 0)
    assert ledger.counters["reverse_source_ports_stream_region_visits"] == 4 * width - 2
    ports.dispose()


def test_regional_stream_budget_failure_releases_stack() -> None:
    ledger = ResourceLedger(max_nodes=1)
    ports = SourceCarryPorts(source_from_value(1593, 10), ledger)
    stream = ports.iter_first_ports()
    with pytest.raises(BlockContextBudgetExceeded):
        next(stream)
    account = next(
        item
        for item in ledger.inventory()
        if item.role == "reverse_source_carry_workspace"
    )
    assert account.nodes == 0
    ports.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("base", "digits", "growth"),
    (
        (2, (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1), 1),
        (2, (0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1), 0),
        (3, (0, 1, 2, 2, 2, 1, 2, 2, 1, 0, 0, 1, 2, 1), 0),
        (3, (2, 2, 0, 2, 2, 2, 1, 0, 1, 2, 0, 1, 0, 1), 1),
        (2, (1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1), 1),
        (2, (0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1), 0),
        (3, (1, 0, 0, 2, 2, 2, 1, 0, 2, 1, 2, 0, 1, 1, 1), 0),
        (3, (2, 1, 1, 2, 2, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1), 1),
    ),
)
def test_issued_binary_ternary_aperture_uses_cached_outer_resets(
    base: int, digits: tuple[int, ...], growth: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    digits = digits[:7] + (0,) * (256 + len(digits) % 2 - len(digits)) + digits[7:]
    source = ExactSource(digits, base, orbit="reverse-add")
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    try:
        assert ports.terminal == growth
        ports.range_transfer(1, 2, 3)
        ports.range_transfer(1, 6, 7)
        expected = pair_sums(successor_digits(digits, base))[4]
        before = ledger.entries, ledger.nodes

        if base == 3:
            assert ports.second_pair(4) == expected
            assert (
                ledger.counters.get("reverse_source_ports_finite_aperture_cells", 0)
                == 0
            )
            return

        def forbidden(*_args: object, **_kwargs: object) -> int:
            raise AssertionError("finite aperture fell through to full descent")

        monkeypatch.setattr(SourceCarryPorts, "_raw_second_pair", forbidden)
        assert ports.second_pair(4) == expected
        assert ledger.counters["reverse_source_ports_finite_aperture_cells"] == 5
        assert (
            ledger.counters["reverse_source_ports_finite_aperture_work"]
            == 40 * (2 * base - 1) ** 2
        )
        assert (ledger.entries, ledger.nodes) == (before[0] + 1, before[1] + 1)
        reads = ledger.counters["reverse_source_pullback_pair_reads"]
        assert ports.second_pair(4) == expected
        assert ledger.counters["reverse_source_pullback_pair_reads"] == reads
        assert ledger.counters["reverse_source_ports_finite_aperture_cells"] == 5
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


def _binary_aperture_digits() -> tuple[int, ...]:
    edge = (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1)
    return edge[:7] + (0,) * 242 + edge[7:]


def test_binary_aperture_preserves_fallback_when_unfunded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    digits = _binary_aperture_digits()
    source = ExactSource(digits, 2, orbit="reverse-add")
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    try:
        assert ports.terminal == 1
        ports.range_transfer(1, 2, 3)
        ports.range_transfer(1, 6, 7)
        original = ledger.reserve

        def reserve(owner: int, *, entries: int = 0, nodes: int = 0) -> None:
            if entries == 40 and nodes == 40:
                raise BlockContextBudgetExceeded("aperture not funded")
            original(owner, entries=entries, nodes=nodes)

        monkeypatch.setattr(ledger, "reserve", reserve)
        assert ports.second_pair(4) == pair_sums(successor_digits(digits, 2))[4]
        assert ledger.counters.get("reverse_source_ports_finite_aperture_cells", 0) == 0
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_binary_aperture_declines_without_issued_outer_resets() -> None:
    digits = _binary_aperture_digits()
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource(digits, 2, orbit="reverse-add"), ledger)
    try:
        assert ports.second_pair(4) == pair_sums(successor_digits(digits, 2))[4]
        assert ledger.counters.get("reverse_source_ports_finite_aperture_cells", 0) == 0
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_short_binary_source_keeps_existing_dispatch() -> None:
    digits = (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1)
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource(digits, 2, orbit="reverse-add"), ledger)
    try:
        ports.range_transfer(1, 2, 3)
        ports.range_transfer(1, 6, 7)
        assert ports.second_pair(4) == pair_sums(successor_digits(digits, 2))[4]
        assert ledger.counters.get("reverse_source_ports_finite_aperture_cells", 0) == 0
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_binary_aperture_bypasses_when_prefix_block_is_already_issued(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary import source_ports

    digits = _binary_aperture_digits()
    source = ExactSource(digits, 2, orbit="reverse-add")
    ledger = ResourceLedger()
    ports = SourceCarryPorts(source, ledger)
    try:
        assert ports.terminal == 1
        ports.range_transfer(1, 2, 3)
        ports.range_transfer(1, 6, 7)
        with monkeypatch.context() as patch:

            def bypass(*_args: object) -> None:
                return None

            patch.setattr(SourceCarryPorts, "_finite_second_pair", bypass)
            expected = ports.second_pair(4)
        assert expected == pair_sums(successor_digits(digits, 2))[4]

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("already-issued prefix should bypass aperture")

        monkeypatch.setattr(source_ports, "finite_pair_layer", forbidden)
        assert ports.second_pair(4) == expected
        assert ledger.counters.get("reverse_source_ports_finite_aperture_cells", 0) == 0
        ports.check_source(source)
        with pytest.raises(ValueError, match="foreign"):
            ports.check_source(ExactSource(digits, 2, orbit="reverse-add"))
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize("block_stack", (False, True))
def test_binary_aperture_returns_when_pair_memo_is_unfunded(
    block_stack: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    digits = _binary_aperture_digits()
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource(digits, 2, orbit="reverse-add"), ledger)
    try:
        assert ports.terminal == 1
        ports.range_transfer(1, 2, 3)
        ports.range_transfer(1, 6, 7)
        before = ledger.entries, ledger.nodes
        original = ledger.reserve

        def reserve(owner: int, *, entries: int = 0, nodes: int = 0) -> None:
            if (entries, nodes) == ((0, 1) if block_stack else (1, 1)):
                raise BlockContextBudgetExceeded("memo not funded")
            original(owner, entries=entries, nodes=nodes)

        monkeypatch.setattr(ledger, "reserve", reserve)
        assert ports.second_pair(4) == pair_sums(successor_digits(digits, 2))[4]
        assert (ledger.entries, ledger.nodes) == before
        assert ledger.counters["reverse_source_ports_finite_aperture_cells"] == 5
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize(
    ("edge", "expected"),
    (
        ((0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1), 0),
        ((1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1), 1),
        ((1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1), 2),
    ),
)
def test_binary_second_pair_decodes_actual_issued_carry_action(
    edge: tuple[int, ...], expected: int
) -> None:
    digits = edge[:7] + (0,) * 242 + edge[7:]
    ledger = ResourceLedger()
    ports = SourceCarryPorts(ExactSource(digits, 2, orbit="reverse-add"), ledger)
    try:
        assert pair_sums(successor_digits(digits, 2))[4] == expected
        ports.range_transfer(2, 4, 5)
        reads = ledger.counters["reverse_source_pullback_pair_reads"]
        assert ports.second_pair(4) == expected
        assert ledger.counters["reverse_source_pullback_pair_reads"] == reads
    finally:
        ports.dispose()
        assert ledger.entries == ledger.nodes == 0
    with pytest.raises(ValueError, match="disposed"):
        ports.second_pair(4)
