"""Complete admitted root reuse, independent of finite quotient aliases."""

from __future__ import annotations

from fractions import Fraction
from typing import cast

import pytest

from number_compiler.api.cli_context import QueryContext
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.number_api import AntihydraTermPayload, NumberCompiler
from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.resources.process_cache import (
    CacheRecordIssuerMismatch,
    ImmutableValue,
    ProcessCache,
)
from number_compiler.resources.temporal_diagnostics import (
    collect_temporal_diagnostics_snapshot,
)
from number_compiler.sequences.antihydra import mahler_cache, mahler_source_actions
from number_compiler.sequences.antihydra.arithmetic_images import (
    ANTIHYDRA_ARITHMETIC_LAW,
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.mahler_action import associated_action
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm
from tests.support.forensic_cache import process_cache_records
from tests.support.reference_arithmetic import (
    literal_mahler_step,
    rational_action_components,
)


@pytest.fixture
def source_cache(monkeypatch: pytest.MonkeyPatch) -> ProcessCache:
    cache = ProcessCache()
    monkeypatch.setattr(mahler_source_actions, "get_process_cache", lambda: cache)
    monkeypatch.setattr(mahler_cache, "get_process_cache", lambda: cache)
    return cache


def _source_action_publisher() -> object:
    """Borrow the private issuer only for deliberate forged-cache tests."""
    publisher: object = object.__getattribute__(
        mahler_source_actions, "_SOURCE_ACTION_PUBLISHER"
    )
    return publisher


def _prepared(extent: int, *, shared_cache: bool = True) -> AntihydraArithmeticTerm:
    term = AntihydraArithmeticTerm(
        extent, shared_cache=shared_cache, max_state_bits=8192
    )
    term.prepare_mahler()
    return term


def _unexpected(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("cold arithmetic construction")


@pytest.mark.parametrize("extent", (1024, 1025, 4096))
def test_complete_parent_hit_precedes_arithmetic_construction(
    extent: int, monkeypatch: pytest.MonkeyPatch, source_cache: ProcessCache
) -> None:
    cache = source_cache
    direct = AntihydraArithmeticTerm(extent, shared_cache=False, max_state_bits=8192)
    expected = associated_action(direct.result())
    cold = _prepared(extent)
    assert associated_action(cold.result()) == expected
    assert cold.ledger.counters["mahler_hashlife_source_action_publications"] == 1
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "complete_composite_candidate", _unexpected
    )
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "_run_candidate", _unexpected
    )
    warm = _prepared(extent)
    assert associated_action(warm.result()) == expected
    assert warm.ledger.counters["mahler_hashlife_source_action_process_hits"] == 1
    assert warm.ledger.counters["mahler_hashlife_source_action_exact_hits"] == 1
    assert warm.ledger.counters["mahler_hashlife_source_action_applied_hits"] == 1
    assert (
        warm.ledger.counters["mahler_hashlife_source_action_applied_parent_hits"] == 1
    )
    assert not warm.ledger.counters.get("antihydra_temporal_balanced_routes", 0)
    before = warm.ledger.mutation_version
    metrics = collect_ledger_metrics(warm.ledger)
    assert metrics.resource_audit_complete
    assert metrics.forbidden_future_payloads == 0
    assert metrics.resource_accounting_mismatch == 0
    assert warm.ledger.mutation_version == before
    assert cache.stats().active_leases == 0


def test_late_demand_consumes_existing_arithmetic_image(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    term = AntihydraArithmeticTerm(1024, shared_cache=False)
    result = term.result()
    workspace = term.arithmetic_workspace
    expected = associated_action(result)
    monkeypatch.setattr(mahler_source_actions, "get_process_cache", _unexpected)
    term.prepare_mahler()
    assert term.arithmetic_workspace is workspace
    assert associated_action(result) == expected
    assert not term.mahler_prepared


def test_retained_binding_rejects_changed_exact_cap_and_disposes() -> None:
    term = _prepared(1024, shared_cache=False)
    result = term.result()
    workspace = term.arithmetic_workspace
    assert workspace is not None and workspace.mahler_bindings is not None
    bindings = workspace.mahler_bindings
    key = workspace.root_source, workspace.root_action
    original = bindings[key]
    extent, offset, cap = original
    assert type(cap) is int
    bindings[key] = extent, offset, cap + 1
    with pytest.raises(ValueError, match="exact occurrence binding"):
        associated_action(result)
    bindings[key] = original
    owner = workspace.mahler_binding_owner
    workspace.dispose()
    assert workspace.mahler_bindings is None
    assert all(
        row.entries == row.nodes == 0
        for row in term.ledger.inventory()
        if row.owner == owner
    )


def test_integer_normal_forms_match_independent_scalar_prefixes() -> None:
    normal = mahler_source_actions.MahlerSourceBoundSafetyAction()
    source, scale, offset = 7, Fraction(1), Fraction(0)
    cap: Fraction | None = None
    for _ in range(513):
        action = normal.to_action()
        actual_scale, actual_offset, actual_cap = rational_action_components(action)
        assert actual_scale == scale
        assert actual_offset == offset
        assert actual_cap == cap
        bit = source & 1
        source, scale, offset, cap = literal_mahler_step(source, scale, offset, cap)
        normal = normal.then_bit(bit)


@pytest.mark.parametrize("epsilon", (0, 1))
def test_source_bound_one_bit_constructor_is_the_exact_predicate_action(
    epsilon: int,
) -> None:
    normal = mahler_source_actions.MahlerSourceBoundSafetyAction.one_bit(epsilon)
    assert normal.wire() == (1, -12 * epsilon, 18 if epsilon == 0 else 6)
    scale, offset, cap = rational_action_components(normal.to_action())
    assert scale == Fraction(3, 2)
    assert offset == Fraction(-3 * epsilon, 2)
    assert cap == (Fraction(9, 4) if epsilon == 0 else Fraction(3, 4))


def test_source_bound_bit_composition_matches_exact_saturating_actions() -> None:
    from number_compiler.arithmetic.fields.consumer_pullback import (
        ExactRational,
        SaturatingAffineAction,
    )

    for word in ((), (0,), (1,), (1, 0, 1), (0, 1, 0, 0, 1)):
        source_action = mahler_source_actions.MahlerSourceBoundSafetyAction()
        direct_action = SaturatingAffineAction.identity()
        for bit in word:
            source_action = source_action.then_bit(bit)
            direct_action = direct_action.then(
                SaturatingAffineAction(
                    ExactRational(3, 2),
                    ExactRational(-3 * bit, 2),
                    ExactRational(9, 4) if bit == 0 else ExactRational(3, 4),
                )
            )
        assert source_action.to_action() == direct_action


@pytest.mark.parametrize(
    "source,offset,cap", ((1, -320989428, -62709102), (41, -297684756, -39404430))
)
def test_finite_aliases_retain_distinct_exact_occurrence_coefficients(
    source: int, offset: int, cap: int
) -> None:
    normal = mahler_source_actions.MahlerSourceBoundSafetyAction()
    for _ in range(16):
        bit = source & 1
        normal = normal.then_bit(bit)
        source = (3 * source + bit) // 2
    assert normal.wire() == (16, offset, cap)


@pytest.mark.parametrize("corruption", ("gain", "cap_minus", "cap_plus"))
def test_poisoned_occurrence_is_rejected_before_candidate_publication(
    corruption: str,
    source_cache: ProcessCache,
) -> None:
    cache = source_cache
    cold = _prepared(1024)
    cold.result()
    with mahler_source_actions.MahlerOccurrenceConsumer(
        cold.ledger, ANTIHYDRA_ARITHMETIC_LAW, shared_cache=True
    ) as consumer:
        lease = consumer.lease
        assert lease is not None
        wire = lease.get_issued((1024, 8), _source_action_publisher())
        assert is_exact_object_tuple(wire)
        altered = list(wire)
        gain, offset, lower, cap = (wire[index] for index in (2, 3, 4, 10))
        assert type(gain) is int and type(offset) is int
        assert type(lower) is int and type(cap) is int
        if corruption == "gain":
            altered[2] = gain + 2
            altered[9] = -12 * (gain + 2 + offset - lower)
        else:
            altered[10] = cap + (-1 if corruption == "cap_minus" else 1)
        assert lease.put_issued(
            (1024, 8),
            cast(tuple[ImmutableValue, ...], tuple(altered)),
            _source_action_publisher(),
        )
    rejected = _prepared(1024)
    with pytest.raises(ValueError, match="source/action domain|centered-11 safety cap"):
        rejected.result()
    assert not any(
        rejected.ledger.counters.get(f"mahler_hashlife_source_action_{kind}_hits", 0)
        for kind in ("exact", "transported", "local", "process")
    )
    assert not rejected.ledger.counters.get(
        "mahler_hashlife_source_action_publications", 0
    )
    assert rejected.arithmetic_workspace is None
    assert cache.stats().active_leases == 0


def test_public_process_lease_cannot_forge_mahler_source_action(
    source_cache: ProcessCache, monkeypatch: pytest.MonkeyPatch
) -> None:
    cold = _prepared(1024)
    expected = associated_action(cold.result())
    with mahler_source_actions.MahlerOccurrenceConsumer(
        cold.ledger, ANTIHYDRA_ARITHMETIC_LAW, shared_cache=True
    ) as consumer:
        lease = consumer.lease
        assert lease is not None
        wire = lease.get_issued((1024, 8), _source_action_publisher())
        assert is_exact_object_tuple(wire)
        full_key = lease.source_qualification, (1024, 8)
        retained_record = process_cache_records(source_cache)[full_key]
        with pytest.raises(CacheRecordIssuerMismatch, match="publisher capability"):
            lease.put((1024, 8), cast(tuple[ImmutableValue, ...], wire))
        assert process_cache_records(source_cache)[full_key] is retained_record

    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "complete_composite_candidate", _unexpected
    )
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "_run_candidate", _unexpected
    )
    warm = _prepared(1024)
    actual = associated_action(warm.result())
    assert actual == expected
    counters = warm.ledger.counters
    assert counters["mahler_hashlife_source_action_lookups"] == 1
    assert counters["mahler_hashlife_source_action_process_hits"] == 1
    assert counters["mahler_hashlife_source_action_exact_hits"] == 1
    assert counters["mahler_hashlife_source_action_applied_hits"] == 1
    assert not counters.get("antihydra_temporal_balanced_routes", 0)
    assert not counters.get("mahler_hashlife_source_action_publications", 0)
    assert source_cache.stats().active_leases == 0


def test_mahler_source_action_counts_refused_gain_and_wire_writes(
    monkeypatch: pytest.MonkeyPatch,
    publication_blocked_cache: ProcessCache,
) -> None:
    cache = publication_blocked_cache
    monkeypatch.setattr(mahler_source_actions, "get_process_cache", lambda: cache)
    term = _prepared(1024)
    term.result()
    counters = term.ledger.counters
    assert counters["mahler_hashlife_source_action_bypasses"] == 2
    assert counters.get("mahler_hashlife_source_action_publications", 0) == 0
    assert cache.stats().entries == cache.stats().active_leases == 0


def test_public_cli_warm_root_skips_both_cold_arithmetic_owners(
    source_cache: ProcessCache, monkeypatch: pytest.MonkeyPatch
) -> None:
    request = parse_request(
        ["antihydra", "--nth", "1024", "--info", "arithmetic.mahler"]
    )
    assert isinstance(request, QueryRequest)
    cold = QueryContext(request, NumberCompiler())
    expected = cold.information()
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "complete_composite_candidate", _unexpected
    )
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "_run_candidate", _unexpected
    )
    warm = QueryContext(request, NumberCompiler())
    assert warm.information() == expected
    payload = warm.term.payload
    assert isinstance(payload, AntihydraTermPayload)
    assert (
        payload.term.ledger.counters[
            "mahler_hashlife_source_action_applied_parent_hits"
        ]
        == 1
    )
    assert "mahler_hashlife_action_lookups" not in payload.term.ledger.counters
    assert "mahler_hashlife_occurrence_lookups" not in payload.term.ledger.counters
    assert source_cache.stats().active_leases == 0


def test_closed_occurrence_consumer_invalidates_its_local_store() -> None:
    term = _prepared(1024, shared_cache=False)
    consumer = mahler_source_actions.MahlerOccurrenceConsumer(
        term.ledger, ANTIHYDRA_ARITHMETIC_LAW, shared_cache=False
    )
    owner = consumer.records.owner
    consumer.close()
    consumer.close()
    with pytest.raises(RuntimeError, match="disposed"):
        consumer.lookup(1024, 8)
    row = next(row for row in term.ledger.inventory() if row.owner == owner)
    assert row.disposed and row.entries == row.nodes == 0


def test_split_source_lookup_preserves_exact_and_transported_hits() -> None:
    term = _prepared(1024, shared_cache=False)
    term.result()
    workspace = term.arithmetic_workspace
    assert workspace is not None
    summary = workspace.image_node(workspace.root_payload).summary
    wire = workspace.mahler_root_wire()
    assert wire is not None
    action = mahler_source_actions.MahlerSourceBoundSafetyAction(*wire)
    consumer = mahler_source_actions.MahlerOccurrenceConsumer(
        term.ledger, ANTIHYDRA_ARITHMETIC_LAW, shared_cache=False
    )
    precision = summary.width
    publisher = summary.residue + (7 << precision)
    consumer.publish_action(summary, action, publisher=publisher)
    assert (
        consumer.lookup(
            precision, summary.residue, source_parts=(summary.residue, 7, precision)
        )
        is not None
    )
    assert (
        consumer.lookup(
            precision, summary.residue, source_parts=(summary.residue, 8, precision)
        )
        is not None
    )
    counters = term.ledger.counters
    assert counters["mahler_hashlife_source_action_exact_hits"] == 1
    assert counters["mahler_hashlife_source_action_transported_hits"] == 1
    with pytest.raises(ValueError, match="cylinder"):
        consumer.lookup(
            precision, summary.residue, source_parts=(summary.residue ^ 1, 7, precision)
        )
    consumer.close()


@pytest.mark.parametrize("corruption", ("wrong_key", "wrong_publisher"))
def test_mahler_local_occurrence_cache_rejects_miskeyed_records(
    corruption: str,
) -> None:
    term = _prepared(1024, shared_cache=False)
    term.result()
    workspace = term.arithmetic_workspace
    assert workspace is not None
    summary = workspace.image_node(workspace.root_payload).summary
    wire = workspace.mahler_root_wire()
    assert wire is not None and all(type(value) is int for value in wire)
    action = mahler_source_actions.MahlerSourceBoundSafetyAction(*wire)
    consumer = mahler_source_actions.MahlerOccurrenceConsumer(
        term.ledger, ANTIHYDRA_ARITHMETIC_LAW, shared_cache=False
    )
    key = summary.width, summary.residue
    consumer.publish_action(summary, action, publisher=summary.residue)
    record = consumer.records[key]

    if corruption == "wrong_key":
        wrong_residue = summary.residue ^ 1
        del consumer.records[key]
        consumer.records[(summary.width, wrong_residue)] = record
        with pytest.raises(ValueError, match="another cylinder"):
            consumer.lookup(summary.width, wrong_residue, source=wrong_residue)
        with pytest.raises(ValueError, match="another cylinder"):
            consumer.normal_action(summary.width, wrong_residue)
    else:
        consumer.records[key] = (record[0], record[1], record[2] ^ 1)
        with pytest.raises(ValueError, match="another cylinder"):
            consumer.lookup(summary.width, summary.residue)
        with pytest.raises(ValueError, match="another cylinder"):
            consumer.normal_action(*key)
    consumer.close()


@pytest.mark.parametrize("extent", (1024, 1025, 2048))
@pytest.mark.parametrize("consumer", ("digit", "value"))
def test_public_arithmetic_warm_root_reuses_complete_source_action_before_cold_discovery(
    extent: int,
    consumer: str,
    source_cache: ProcessCache,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def observe(term: AntihydraArithmeticTerm) -> int:
        return term.digit(2) if consumer == "digit" else term.value()

    cold = AntihydraArithmeticTerm(extent, max_state_bits=8192, shared_cache=True)
    expected = observe(cold)
    assert cold.ledger.counters["antihydra_hashlife_source_action_publications"] == 1
    assert cold.ledger.counters["antihydra_hashlife_source_action_active"] == 1
    assert cold.arithmetic_workspace is not None
    assert cold.arithmetic_workspace.mahler_bindings is None

    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "complete_composite_candidate", _unexpected
    )
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "_run_candidate", _unexpected
    )
    warm = AntihydraArithmeticTerm(extent, max_state_bits=8192, shared_cache=True)
    assert observe(warm) == expected
    counters = warm.ledger.counters
    assert counters["antihydra_hashlife_source_action_process_hits"] == 1
    assert counters["antihydra_hashlife_source_action_exact_hits"] == 1
    assert counters["antihydra_hashlife_source_action_applied_hits"] == 1
    assert counters["antihydra_hashlife_source_action_applied_parent_hits"] == 1
    assert counters.get("antihydra_arithmetic_temporal_balanced_routes", 0) == 0
    assert warm.arithmetic_workspace is not None
    assert warm.arithmetic_workspace.mahler_bindings is None
    if consumer == "digit":
        assert counters["antihydra_arithmetic_point_germ_demands"] == 1
        assert counters.get("antihydra_arithmetic_fiber_endpoint_demands", 0) == 0

    before = warm.ledger.mutation_version
    row = next(
        row
        for row in collect_temporal_diagnostics_snapshot(warm.ledger).macrocells
        if row.family == "antihydra"
    )
    assert row.source_action.process_hits == row.source_action.applied_parent_hits == 1
    assert row.source_action.transported_hits == 0
    assert row.cache_scope == "source_cylinder"
    assert warm.ledger.mutation_version == before
    metrics = collect_ledger_metrics(warm.ledger)
    assert metrics.resource_audit_complete
    assert (
        metrics.resource_accounting_mismatch == metrics.forbidden_future_payloads == 0
    )
    assert source_cache.stats().active_leases == 0


def test_digit_source_action_reuse_keeps_small_and_bypass_paths_cold(
    source_cache: ProcessCache,
) -> None:
    small = AntihydraArithmeticTerm(256, max_state_bits=8192, shared_cache=True)
    _ = small.digit(2)
    assert "antihydra_hashlife_source_action_lookups" not in small.ledger.counters

    bypass = AntihydraArithmeticTerm(1024, max_state_bits=8192, shared_cache=False)
    _ = bypass.digit(2)
    assert "antihydra_hashlife_source_action_lookups" not in bypass.ledger.counters
    assert source_cache.stats().active_leases == 0


def test_digit_publication_is_reused_by_later_mahler_consumer(
    source_cache: ProcessCache, monkeypatch: pytest.MonkeyPatch
) -> None:
    digit_term = AntihydraArithmeticTerm(1024, max_state_bits=8192, shared_cache=True)
    expected_digit = digit_term.digit(2)
    assert (
        digit_term.ledger.counters["antihydra_hashlife_source_action_publications"] == 1
    )

    reference = _prepared(1024, shared_cache=False)
    expected_action = associated_action(reference.result())
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "complete_composite_candidate", _unexpected
    )
    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "_run_candidate", _unexpected
    )
    warm = _prepared(1024)
    assert associated_action(warm.result()) == expected_action
    assert warm.ledger.counters["mahler_hashlife_source_action_process_hits"] == 1
    assert (
        warm.ledger.counters["mahler_hashlife_source_action_applied_parent_hits"] == 1
    )
    assert expected_digit in (0, 1)
    assert source_cache.stats().active_leases == 0


def test_digit_cache_reset_and_changed_extent_require_new_admission(
    source_cache: ProcessCache,
) -> None:
    first = AntihydraArithmeticTerm(1024)
    expected = first.digit(2)
    source_cache.reset()
    for extent in (1024, 1025):
        term = AntihydraArithmeticTerm(extent)
        assert term.digit(2) == AntihydraArithmeticTerm(
            extent, shared_cache=False
        ).digit(2)
        assert term.ledger.counters["antihydra_hashlife_source_action_misses"] == 1
        assert (
            term.ledger.counters["antihydra_hashlife_source_action_applied_hits"] == 0
        )
    # Reset invalidates process authority, not an independently admitted local image.
    assert first.digit(2) == expected
    with pytest.raises(ValueError, match="budget exceeded"):
        AntihydraArithmeticTerm(1024, max_state_bits=1024).digit(2)
    assert source_cache.stats().active_leases == 0
