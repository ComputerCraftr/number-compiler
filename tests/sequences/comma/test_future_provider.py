"""Bounded contract tests for the preparatory semantic FutureCID provider."""

from __future__ import annotations

import copy
from collections.abc import Callable, Mapping
from dataclasses import FrozenInstanceError, replace
from pathlib import Path
from types import MappingProxyType
from typing import cast

import pytest

from devtools.verification.comma_semantic_future_artifact import source_mdd_fields
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.sequences.comma import (
    future_authority,
    future_provider,
    future_provider_codec,
    kernel_admission,
)
from number_compiler.sequences.comma.boundary_chart import PERIOD
from number_compiler.sequences.comma.boundary_quotient import (
    BoundaryState,
    boundary_source_index,
)
from number_compiler.sequences.comma.future_provider_memory import (
    RetainedSemanticFutureProvider,
)
from number_compiler.sequences.comma.future_source_mdd import FutureSourceMDD
from number_compiler.sequences.comma.power import CommaTerm
from tests.support.comma_future_provider_fixture import (
    candidate_record as _candidate_record,
)
from tests.support.comma_future_provider_fixture import (
    canonical_bytes as _canonical_bytes,
)
from tests.support.comma_future_provider_fixture import (
    fixture_admission as _fixture_admission,
)
from tests.support.comma_future_provider_fixture import (
    install_synthetic_registry as _install_synthetic_registry,
)
from tests.support.comma_future_provider_fixture import (
    provider_classes,
    provider_source_classes,
    workspace_owner,
)
from tests.support.comma_future_provider_fixture import (
    work_log as _work_log,
)


def _record_list(record: dict[str, object], field: str) -> list[object]:
    value = record[field]
    assert isinstance(value, list)
    return cast(list[object], value)


def _selected_fixture_fork(
    provider: future_provider.SemanticFutureProvider
    | future_provider.SemanticFutureProviderLease,
    charge_work: Callable[[int], None],
) -> tuple[
    BoundaryState,
    tuple[BoundaryState, BoundaryState],
    future_provider.UnrankedChildSelection,
]:
    source = BoundaryState("N", 2, 3)
    children = (BoundaryState("N", 2, 1), BoundaryState("N", 2, 2))
    return (
        source,
        children,
        provider.select_unique_unranked_child(source, charge_work=charge_work),
    )


def _stage_artifact(term: CommaTerm, path: Path) -> None:
    stage = cast(
        Callable[[Path], None],
        object.__getattribute__(term, "_stage_global_future_provider_artifact"),
    )
    stage(path)


def test_structural_parser_decodes_nested_boundary_binding_without_authority() -> None:
    charges, charge_work = _work_log()
    parsed = future_provider.parse_future_candidate(
        _candidate_record(), charge_work=charge_work
    )

    assert len(parsed.source_classes.roots) == 16
    assert parsed.classes[2].control == future_provider.FutureControl("fork", 2)
    assert parsed.classes[2].ordered_children == (1, 2)
    assert parsed.classes[2].rank is None
    assert parsed.source_classes.lookup(BoundaryState("N", 2, 0)) == 0
    assert parsed.source_classes.lookup(BoundaryState("N", 2, 1)) == 1
    assert parsed.source_classes.lookup(BoundaryState("Z", 2, 0)) == 2
    assert sum(charges) >= len(parsed.source_classes.nodes)


def test_read_only_root_mapping_uses_the_same_bounded_canonical_digest() -> None:
    record = _candidate_record()
    read_only_record = MappingProxyType(record)
    charges, charge_work = _work_log()
    parsed_dict = future_provider.parse_future_candidate(
        record, charge_work=charge_work
    )
    parsed_read_only = future_provider.parse_future_candidate(
        read_only_record, charge_work=charge_work
    )
    assert parsed_read_only.artifact_sha256 == parsed_dict.artifact_sha256
    assert parsed_read_only.source_classes == parsed_dict.source_classes
    assert parsed_read_only.classes == parsed_dict.classes

    charges, charge_work = _work_log()
    expected_charges, expected_charge = _work_log()
    future_provider.preflight_future_candidate(
        read_only_record, charge_work=expected_charge
    )
    expected_preflight_work = sum(expected_charges)
    charges.clear()
    callback_charge_totals: list[int] = []

    def observe_preparse(_record: Mapping[str, object]) -> None:
        callback_charge_totals.append(sum(charges))

    with pytest.raises(PermissionError, match="no kernel-admitted"):
        future_provider.SemanticFutureProvider.from_record(
            read_only_record,
            charge_work=charge_work,
            _before_parse=observe_preparse,
        )
    assert callback_charge_totals == [expected_preflight_work]


def test_empty_registry_rejects_structurally_valid_candidate(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    empty_registry: Mapping[str, kernel_admission.KernelInstanceAdmission] = (
        MappingProxyType({})
    )
    monkeypatch.setattr(future_provider, "_ADMITTED_KERNEL_INSTANCES", empty_registry)
    _charges, charge_work = _work_log()
    with pytest.raises(PermissionError, match="no kernel-admitted"):
        future_provider.SemanticFutureProvider.from_record(
            _candidate_record(), charge_work=charge_work
        )


@pytest.mark.parametrize(
    "field",
    (
        "refinement_rounds",
        "refinement_collision_witnesses",
        "seam_is_projected_from_cid",
        "seam_projection_collision",
    ),
)
def test_runtime_schema_rejects_source_discovery_diagnostics(field: str) -> None:
    record = _candidate_record()
    record[field] = None
    _charges, charge_work = _work_log()
    with pytest.raises(ValueError, match="supported schema"):
        future_provider.parse_future_candidate(record, charge_work=charge_work)


def test_private_term_staging_rejects_unadmitted_artifact_and_closes_store(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    empty_registry: Mapping[str, kernel_admission.KernelInstanceAdmission] = (
        MappingProxyType({})
    )
    monkeypatch.setattr(future_provider, "_ADMITTED_KERNEL_INSTANCES", empty_registry)
    candidate_path = tmp_path / "unadmitted-future.json"
    candidate_path.write_bytes(_canonical_bytes(_candidate_record()))
    term = CommaTerm(1)

    with pytest.raises(PermissionError, match="no kernel-admitted"):
        _stage_artifact(term, candidate_path)

    assert term.retained_global_future_provider is None
    assert term.ledger.counters.get("comma_future_provider_load_failures", 0) == 1
    assert term.ledger.counters.get("comma_future_provider_closes", 0) == 1
    term.close()
    assert term.ledger.counters.get("comma_future_provider_closes", 0) == 1


def test_private_term_staging_rejects_query_progress_before_reading_artifact(
    tmp_path: Path,
) -> None:
    term = CommaTerm(1)
    assert term.materialize() == 20
    missing_path = tmp_path / "must-not-be-read.json"

    with pytest.raises(ValueError, match="only allowed before use"):
        _stage_artifact(term, missing_path)

    assert term.retained_global_future_provider is None
    assert term.ledger.counters.get("comma_future_provider_load_requests", 0) == 0


def test_in_memory_record_bounds_unknown_metadata_before_serializing(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    record["unexpected_metadata"] = {
        "untrusted": "x" * future_provider.MAX_CANDIDATE_BYTES
    }
    charges, charge_work = _work_log()

    def reject_serialize(_record: Mapping[str, object]) -> str:
        raise AssertionError("oversized input reached canonical serialization")

    monkeypatch.setattr(future_provider, "future_candidate_sha256", reject_serialize)
    callback_calls: list[bool] = []

    def record_before_parse(_record: Mapping[str, object]) -> None:
        callback_calls.append(True)

    with pytest.raises(ValueError, match="bounded JSON size"):
        future_provider.SemanticFutureProvider.from_record(
            record,
            charge_work=charge_work,
            _before_parse=record_before_parse,
        )
    assert sum(charges) > 0
    assert callback_calls == []


def test_record_callback_cannot_mutate_the_bounded_parse_snapshot(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    expected_controls = copy.deepcopy(record["controls"])
    original_digest = future_provider_codec.future_candidate_sha256
    observed_snapshots: list[Mapping[str, object]] = []
    charges, charge_work = _work_log()

    def mutate_original(original: Mapping[str, object]) -> None:
        assert original is record
        _record_list(record, "controls")[2] = ["landmine", None]
        record["unexpected_metadata"] = {"after_snapshot": "x" * 100_000}

    def observe_digest(snapshot: Mapping[str, object]) -> str:
        observed_snapshots.append(snapshot)
        assert snapshot is not record
        assert snapshot["controls"] == expected_controls
        assert "unexpected_metadata" not in snapshot
        return original_digest(snapshot)

    monkeypatch.setattr(
        future_provider_codec, "future_candidate_sha256", observe_digest
    )
    with pytest.raises(PermissionError, match="no kernel-admitted"):
        future_provider.SemanticFutureProvider.from_record(
            record,
            charge_work=charge_work,
            _before_parse=mutate_original,
        )

    assert len(observed_snapshots) == 1
    assert sum(charges) > 0


def test_in_memory_record_bounds_json_depth_and_integer_width() -> None:
    charges, charge_work = _work_log()
    too_deep = _candidate_record()
    nested: object = None
    for _ in range(future_provider.MAX_CANDIDATE_JSON_DEPTH + 1):
        nested = [nested]
    too_deep["unexpected_metadata"] = {"nested": nested}
    with pytest.raises(ValueError, match="nesting exceeds its bound"):
        future_provider.parse_future_candidate(too_deep, charge_work=charge_work)
    assert sum(charges) > 0

    charges.clear()
    too_wide = _candidate_record()
    too_wide["unexpected_metadata"] = 1 << (future_provider.MAX_CANDIDATE_BYTES * 4)
    with pytest.raises(ValueError, match="integer exceeds"):
        future_provider.parse_future_candidate(too_wide, charge_work=charge_work)
    assert sum(charges) > 0


@pytest.mark.parametrize(
    ("mutation", "query"),
    (
        ("source_tuple", "source"),
        ("class_tuple", "source"),
        ("control", "row"),
        ("rank", "row"),
    ),
)
def test_provider_leases_reject_altered_tables_and_rows(
    mutation: str,
    query: str,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    digest = _install_synthetic_registry(monkeypatch, record, charge_work)
    ledger = ResourceLedger(max_nodes=65_536, max_cache_entries=2)
    store = future_provider.SemanticFutureProviderStore(ledger)
    lease = store.load_record(record, charge_work=charge_work)
    provider = store.get(digest).resolve_provider()

    if mutation == "source_tuple":
        original = provider_source_classes(provider)
        altered = FutureSourceMDD(original.nodes, original.roots)
        object.__setattr__(provider, "_source_classes", altered)
    elif mutation == "class_tuple":
        object.__setattr__(
            provider,
            "_classes",
            tuple(row for row in provider_classes(provider)),
        )
    elif mutation == "control":
        object.__setattr__(provider_classes(provider)[2].control, "kind", "landmine")
    else:
        object.__setattr__(provider_classes(provider)[2], "rank", 0)

    with pytest.raises(PermissionError, match="provider|row"):
        if query == "source":
            lease.source_class(BoundaryState("N", 2, 0), charge_work=charge_work)
        else:
            lease.class_row(2, charge_work=charge_work)
    store.close()


def test_warm_class_row_guard_checks_only_its_signature(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    digest = _install_synthetic_registry(monkeypatch, record, charge_work)
    ledger = ResourceLedger(max_nodes=65_536, max_cache_entries=2)
    store = future_provider.SemanticFutureProviderStore(ledger)
    lease = store.load_record(record, charge_work=charge_work)
    provider = store.get(digest).resolve_provider()
    object.__setattr__(provider_classes(provider)[1], "rank", 7)

    def reject_full_validation(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("warm lookup must not reparse or hash the full table")

    monkeypatch.setattr(future_provider, "validate_record", reject_full_validation)
    monkeypatch.setattr(FutureSourceMDD, "validate", reject_full_validation)
    monkeypatch.setattr(
        future_provider,
        "future_candidate_sha256",
        reject_full_validation,
    )
    row = lease.class_row(2, charge_work=charge_work)
    assert row.control == future_provider.FutureControl("fork", 2)
    assert lease.source_class(BoundaryState("N", 2, 0), charge_work=charge_work) == 0
    store.close()


def test_future_control_rejects_kind_equality_aliases() -> None:
    class ForkKindAlias:
        def __eq__(self, other: object) -> bool:
            return other == "fork"

    with pytest.raises(ValueError, match="unknown future class control"):
        future_authority.FutureControl(
            cast(future_authority.FutureControlKind, ForkKindAlias()),
            2,
        )


def test_preflight_charges_before_validation_and_in_bounded_string_chunks() -> None:
    malformed = _candidate_record()
    malformed["unexpected_metadata"] = {1: "bad object key"}
    refused_charges: list[int] = []

    def no_budget(amount: int) -> None:
        refused_charges.append(amount)
        raise RuntimeError("work budget exhausted")

    with pytest.raises(RuntimeError, match="work budget exhausted"):
        future_provider.preflight_future_candidate(malformed, charge_work=no_budget)
    assert refused_charges == [1]

    large_string_record = _candidate_record()
    large_string_record["unexpected_metadata"] = {"ignored": "\x01" * 100_000}
    charges, charge_work = _work_log()
    future_provider.preflight_future_candidate(
        large_string_record, charge_work=charge_work
    )
    expected_size_units = (
        len(_canonical_bytes(large_string_record)) + 65_535
    ) // 65_536
    assert sum(charges) == expected_size_units
    assert len(charges) > 1


def test_lease_rejects_a_total_fake_store_and_direct_unretained_binding() -> None:
    class FakeStore:
        def resolve_checked(self, _digest: str, _token: ArenaToken) -> object:
            raise AssertionError("fake store should never resolve")

    with pytest.raises(TypeError, match="exact provider store"):
        future_provider.SemanticFutureProviderLease(
            cast(future_provider.SemanticFutureProviderStore, FakeStore()),
            "0" * 64,
            ArenaToken("fake-provider-store"),
        )

    ledger = ResourceLedger(max_nodes=64, max_cache_entries=1)
    store = future_provider.SemanticFutureProviderStore(ledger)

    def forged_resolver(*_args: object) -> future_provider.SemanticFutureProvider:
        return cast(future_provider.SemanticFutureProvider, object())

    store.__dict__["resolve_index"] = forged_resolver
    forged = future_provider.SemanticFutureProviderLease(
        store,
        "0" * 64,
        cast(ArenaToken, object.__getattribute__(store, "_token")),
    )
    with pytest.raises(RuntimeError, match="no longer retained"):
        _ = forged.class_count
    store.close()


def test_admitted_provider_selects_one_slot_and_preserves_literal_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    charges, charge_work = _work_log()
    digest = _install_synthetic_registry(monkeypatch, record, charge_work)
    store = future_provider.SemanticFutureProviderStore(ResourceLedger())
    lease = store.load_record(record, charge_work=charge_work)
    provider = lease.resolve_provider()
    # Source index 3 is deliberately distinct from the synthetic table's CID 2.
    # This ensures the selection follows the source-to-CID map before reading
    # the class row, rather than treating the source offset as a class ID.
    source = BoundaryState("N", 2, 3)
    source_index = boundary_source_index(source)
    assert source_index == 3

    selection = provider.select_unique_unranked_child(source, charge_work=charge_work)
    n_child = object()
    z_child = object()
    assert provider.artifact_sha256 == digest
    assert provider.runtime_admitted
    assert not provider.global_release_admitted
    with pytest.raises(PermissionError, match="global release authority"):
        provider.require_global_release_admission()
    assert selection.source == source
    assert selection.source_class == 2
    assert selection.source_class != source_index
    assert selection.fork_coefficient == 2
    assert selection.ordered_child_classes == (1, 2)
    assert selection.selected_slot == 1
    assert selection.selected_class == 2
    assert selection.select_literal((n_child, z_child)) is z_child
    assert sum(charges) >= len(provider_source_classes(provider).nodes)
    store.close()


def test_future_source_uses_one_phase_during_charging(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)
    with future_provider.SemanticFutureProviderStore(ResourceLedger()) as store:
        provider = store.load_record(record, charge_work=charge_work)
        source = BoundaryState("N", 2, 3)

        def shift_during_lookup(_amount: int) -> None:
            object.__setattr__(source, "exponent_residue", 0)

        assert provider.source_class(source, charge_work=shift_during_lookup) == 2
        assert provider.source_class(source, charge_work=charge_work) == 0
        source = BoundaryState("N", 2, 3)
        with pytest.raises(ValueError, match="selection source changed during lookup"):
            provider.select_unique_unranked_child(
                source, charge_work=shift_during_lookup
            )


def test_selection_rejects_a_foreign_provider_with_matching_queried_rows(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A CID tuple is not a semantic authority across provider artifacts."""
    from number_compiler.sequences.comma.semantic_branch import (
        validate_selection_class_bindings,
    )

    record_a = _candidate_record()
    record_b = _candidate_record()
    source_map = bytearray([2]) * future_provider_codec.SOURCE_COUNT
    source_map[0], source_map[1] = 0, 1
    # Change an unrelated source entry.  The queried source and both queried
    # child rows retain their class values, but the artifact authority changes.
    assert source_map[4] == 2
    source_map[4] = 1
    record_b.update(source_mdd_fields(source_map))

    _charges, charge_work = _work_log()
    digest_a, admission_a = _fixture_admission(record_a, charge_work)
    digest_b, admission_b = _fixture_admission(record_b, charge_work)
    assert digest_a != digest_b
    monkeypatch.setattr(
        future_provider,
        "_ADMITTED_KERNEL_INSTANCES",
        MappingProxyType({digest_a: admission_a, digest_b: admission_b}),
    )
    store_a = future_provider.SemanticFutureProviderStore(ResourceLedger())
    store_b = future_provider.SemanticFutureProviderStore(ResourceLedger())
    provider_a = store_a.load_record(
        record_a, charge_work=charge_work
    ).resolve_provider()
    provider_b = store_b.load_record(
        record_b, charge_work=charge_work
    ).resolve_provider()
    source, children, selection = _selected_fixture_fork(provider_a, charge_work)

    with pytest.raises(PermissionError, match="another provider generation"):
        validate_selection_class_bindings(
            source,
            children,
            selection,
            provider_b,
            charge_work=charge_work,
        )
    store_a.close()
    store_b.close()


def test_provider_binding_fields_cannot_be_reassigned(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)
    store = future_provider.SemanticFutureProviderStore(ResourceLedger())
    lease = store.load_record(record, charge_work=charge_work)
    provider = lease.resolve_provider()

    forged_bindings: tuple[tuple[str, object], ...] = (
        ("_source_classes", ()),
        ("_classes", ()),
        ("_digest", "forged-digest"),
        ("_admission", object()),
    )
    for field, value in forged_bindings:
        with pytest.raises(FrozenInstanceError):
            setattr(provider, field, value)

    assert provider.runtime_admitted
    assert lease.runtime_admitted
    assert provider.artifact_sha256
    store.close()


def test_release_authority_requires_exact_global_theorem_and_all_claims() -> None:
    registered_before = future_provider.registered_global_release_artifact_sha256()
    digest = "a" * 64
    assert future_authority.GLOBAL_RELEASE_THEOREM_ID == (
        "Comma_Semantic_Release.comma_semantic_producer_global_release_contract"
    )
    assert future_authority.GLOBAL_RELEASE_CONTRACT_ID == (
        "comma-semantic-producer-global-release-v2"
    )
    assert "producer-writer-point-and-prefix-refinement" in (
        future_authority.GLOBAL_RELEASE_CLAIMS
    )
    fixture = kernel_admission.KernelInstanceAdmission(
        artifact_sha256=digest,
        instance_id=future_authority.FINITE_TEST_FIXTURE_SESSION_ID,
        theorem_id=future_authority.FINITE_TEST_FIXTURE_THEOREM_ID,
        contract_id=future_authority.FINITE_TEST_FIXTURE_CONTRACT_ID,
        claims=future_authority.FINITE_TEST_FIXTURE_CLAIMS,
        scope=future_authority.FINITE_TEST_FIXTURE_SCOPE,
    )
    assert future_authority.registered_admission_matches(fixture, digest)
    assert not future_authority.global_release_admission_matches(fixture, digest)

    # These release-shaped records are deliberately incomplete contract probes;
    # they must not change production admission.
    release_shape = kernel_admission.KernelInstanceAdmission(
        artifact_sha256=digest,
        instance_id=future_authority.GLOBAL_RELEASE_SESSION_ID,
        theorem_id=future_authority.GLOBAL_RELEASE_THEOREM_ID,
        contract_id=future_authority.GLOBAL_RELEASE_CONTRACT_ID,
        claims=future_authority.GLOBAL_RELEASE_CLAIMS,
        scope=kernel_admission.KERNEL_RELEASE_SCOPE,
    )
    missing_claim_probes = tuple(
        replace(release_shape, claims=release_shape.claims - {claim})
        for claim in future_authority.GLOBAL_RELEASE_CLAIMS
    )
    malformed = (
        replace(release_shape, theorem_id="comma_semantic_global_release_safety"),
        replace(
            release_shape,
            theorem_id=(
                "Comma_Semantic_Global_Safety.comma_semantic_global_release_safety"
            ),
        ),
        replace(release_shape, theorem_id="unrelated.nonempty_theorem"),
        *missing_claim_probes,
        replace(release_shape, instance_id="another Isabelle session"),
        replace(
            release_shape,
            contract_id=future_provider.FUTURE_PROVIDER_CONTRACT,
        ),
        replace(
            release_shape,
            contract_id="comma-semantic-global-release-safety-v1",
        ),
    )
    for probe in malformed:
        assert not future_authority.registered_admission_matches(probe, digest)
        assert not future_authority.global_release_admission_matches(probe, digest)

    assert (
        future_provider.registered_global_release_artifact_sha256() == registered_before
    )


def test_provider_rejects_digest_changes_to_control_children_or_rank(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    digest = _install_synthetic_registry(monkeypatch, record, charge_work)
    assert digest

    mutations: tuple[tuple[str, Callable[[dict[str, object]], None]], ...] = (
        (
            "control",
            lambda candidate: _record_list(candidate, "controls").__setitem__(
                2, ["fork", 3]
            ),
        ),
        (
            "ordered children",
            lambda candidate: _record_list(candidate, "ordered_children").__setitem__(
                2, [2, 1]
            ),
        ),
        (
            "rank",
            lambda candidate: _record_list(
                candidate, "class_rank_candidate"
            ).__setitem__(0, 7),
        ),
    )
    for _name, mutate in mutations:
        forged = copy.deepcopy(record)
        mutate(forged)
        # Local parsing checks representation only; the registered theorem
        # digest is what binds exact controls, ordered edges, and checked ranks.
        future_provider.parse_future_candidate(forged, charge_work=charge_work)
        with pytest.raises(PermissionError, match="no kernel-admitted"):
            future_provider.SemanticFutureProvider.from_record(
                forged, charge_work=charge_work
            )


def _assert_rejected_candidate_field(
    field: str, replacement: object, message: str
) -> None:
    record = _candidate_record()
    record[field] = replacement
    _charges, charge_work = _work_log()
    with pytest.raises(ValueError, match=message):
        future_provider.parse_future_candidate(record, charge_work=charge_work)


@pytest.mark.parametrize(
    ("field", "replacement", "message"),
    [
        ("format", "comma-semantic-future-candidate-v1", "version"),
        ("state_universe", "N/Z only", "source universe"),
        ("class_rank_candidate", [0, True, None], "rank"),
    ],
)
def test_parser_rejects_version_universe_and_rank_type_mismatch(
    field: str, replacement: object, message: str
) -> None:
    _assert_rejected_candidate_field(field, replacement, message)


@pytest.mark.parametrize(
    ("field", "replacement"),
    [("controls", None), ("ordered_children", {}), ("class_rank_candidate", None)],
)
def test_parser_reports_wrong_array_types_as_type_errors(
    field: str, replacement: object
) -> None:
    record = _candidate_record()
    record[field] = replacement
    _charges, charge_work = _work_log()
    with pytest.raises(TypeError):
        future_provider.parse_future_candidate(record, charge_work=charge_work)


@pytest.mark.parametrize(
    ("field", "replacement", "message"),
    [
        (
            "controls",
            [["landmine", None], ["fork", 2], ["unknown", 2]],
            "neither Fork nor Landmine",
        ),
        (
            "ordered_children",
            [[None, None], [0, 0], [3, 1]],
            "leaves the class table",
        ),
        (
            "ordered_children",
            [[2, None], [0, 0], [1, 2]],
            "Landmine row carries",
        ),
        (
            "ordered_children",
            [[None, None], [0, None], [1, 2]],
            "Fork row lost",
        ),
    ],
)
def test_parser_rejects_malformed_control_and_ordered_child_rows(
    field: str,
    replacement: object,
    message: str,
) -> None:
    _assert_rejected_candidate_field(field, replacement, message)


def test_parser_rejects_malformed_and_out_of_range_source_maps() -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()

    truncated = copy.deepcopy(record)
    truncated["source_roots"] = [0]
    with pytest.raises(ValueError, match="node bound"):
        future_provider.parse_future_candidate(truncated, charge_work=charge_work)

    noncanonical = copy.deepcopy(record)
    noncanonical["source_radices"] = [4, 3, 7, 11]
    with pytest.raises(ValueError, match="radices"):
        future_provider.parse_future_candidate(noncanonical, charge_work=charge_work)

    out_of_range = copy.deepcopy(record)
    out_of_range["source_roots"] = [65_536] * 16
    with pytest.raises(ValueError, match="structural contract"):
        future_provider.parse_future_candidate(out_of_range, charge_work=charge_work)


@pytest.mark.parametrize(
    ("kind", "coefficient", "phase"),
    [("X", 2, 0), ("N", 1, 0), ("Z", 2, PERIOD), ("N", True, 0)],
)
def test_boundary_state_rejects_invalid_future_source_coordinates(
    kind: str, coefficient: int, phase: int
) -> None:
    with pytest.raises(ValueError):
        BoundaryState(kind, coefficient, phase)  # type: ignore[arg-type]


def test_store_rejects_changed_inputs_and_failed_publication_is_atomic(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)
    ledger = ResourceLedger(max_nodes=65_536, max_cache_entries=4)
    store = future_provider.SemanticFutureProviderStore(ledger)
    original_path = tmp_path / "original-future.json"
    original_path.write_bytes(_canonical_bytes(record))
    retained = store.load_file(original_path, charge_work=charge_work)
    assert retained.artifact_sha256

    changed = copy.deepcopy(record)
    _record_list(changed, "controls")[2] = ["fork", 3]
    before = ledger.snapshot()
    with pytest.raises(PermissionError, match="no kernel-admitted"):
        store.load_record(changed, charge_work=charge_work)
    assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)

    changed_path = tmp_path / "changed-future.json"
    changed_path.write_bytes(_canonical_bytes(changed))
    with pytest.raises(PermissionError, match="no kernel-admitted"):
        store.load_file(changed_path, charge_work=charge_work)
    assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)
    assert (
        store.get(retained.artifact_sha256).artifact_sha256 == retained.artifact_sha256
    )
    assert ledger.counters["comma_future_provider_load_failures"] == 2
    store.close()


def test_store_budget_refusal_and_reset_reclaim_all_provider_nodes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)

    limited = ResourceLedger(max_nodes=32, max_cache_entries=1)
    refused = future_provider.SemanticFutureProviderStore(limited)

    def reject_parse(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("budget should be reserved before tuple decoding")

    with monkeypatch.context() as patcher:
        patcher.setattr(
            future_provider,
            "_parse_preflighted_future_candidate",
            reject_parse,
        )
        with pytest.raises(BlockContextBudgetExceeded):
            refused.load_record(record, charge_work=charge_work)
    assert limited.entries == limited.nodes == 0
    refused.close()

    publish_limited = ResourceLedger(max_nodes=29_500, max_cache_entries=1)
    publish_refused = future_provider.SemanticFutureProviderStore(publish_limited)
    occupied = publish_limited.register("publication-test-occupant", "test")
    publish_limited.reserve(occupied, entries=1)
    try:
        with pytest.raises(BlockContextBudgetExceeded):
            publish_refused.load_record(record, charge_work=charge_work)
        assert publish_limited.entries == 1 and publish_limited.nodes == 0
        workspace = publish_limited.inventory_owner(workspace_owner(publish_limited))
        assert workspace.nodes == 0
        assert publish_limited.counters["comma_future_provider_load_failures"] == 1
    finally:
        publish_limited.release(occupied, entries=1)
        publish_refused.close()
    assert publish_limited.entries == publish_limited.nodes == 0

    ledger = ResourceLedger(max_nodes=49_152, max_cache_entries=4)
    store = future_provider.SemanticFutureProviderStore(ledger)
    old = store.load_record(record, charge_work=charge_work)
    selection = old.select_unique_unranked_child(
        BoundaryState("N", 2, 3), charge_work=charge_work
    )
    assert selection.matches_provider(old)
    assert ledger.entries == 1 and ledger.nodes > 0
    store.reset()
    assert ledger.entries == ledger.nodes == 0
    assert not old.runtime_admitted
    assert not selection.matches_provider(old)
    with pytest.raises(RuntimeError, match="stale"):
        _ = old.class_count

    current = store.load_record(record, charge_work=charge_work)
    assert current.runtime_admitted
    assert not selection.matches_provider(current)
    removed_digest = current.artifact_sha256
    providers = cast(
        OwnedMemo[str, RetainedSemanticFutureProvider],
        object.__getattribute__(store, "_providers"),
    )
    del providers[removed_digest]
    assert not current.runtime_admitted
    with pytest.raises(RuntimeError, match="no longer retained"):
        _ = current.class_count
    with pytest.raises(KeyError, match="not been loaded"):
        store.get(removed_digest)
    assert ledger.entries == ledger.nodes == 0
    store.close()
    assert ledger.entries == ledger.nodes == 0
    assert not current.runtime_admitted
    with pytest.raises(RuntimeError, match="stale"):
        _ = current.class_count
    store.close()


def test_provider_selection_refuses_class_with_two_unranked_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    record = _candidate_record()
    _record_list(record, "ordered_children")[2] = [2, 2]
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)
    store = future_provider.SemanticFutureProviderStore(ResourceLedger())
    provider = store.load_record(record, charge_work=charge_work)
    with pytest.raises(ValueError, match="no unique unranked child"):
        provider.select_unique_unranked_child(
            BoundaryState("N", 2, 2), charge_work=charge_work
        )
    store.close()


def test_boundary_source_rejects_equality_aliases() -> None:
    class NKindAlias:
        def __eq__(self, other: object) -> bool:
            return other == "N"

    with pytest.raises(ValueError, match="invalid comma boundary constructor"):
        BoundaryState(NKindAlias(), 2, 0)  # type: ignore[arg-type]


def test_unranked_selection_requires_provider_issuance() -> None:
    with pytest.raises(TypeError, match="checked provider selection issuer"):
        future_provider.UnrankedChildSelection(
            BoundaryState("N", 2, 0),
            2,
            2,
            (True, False),
            0,
        )


def test_issued_selection_rejects_boolean_cid_aliases(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.comma.semantic_branch import (
        validate_selection_class_bindings,
    )

    record = _candidate_record()
    _charges, charge_work = _work_log()
    _install_synthetic_registry(monkeypatch, record, charge_work)
    store = future_provider.SemanticFutureProviderStore(ResourceLedger())
    provider = store.load_record(record, charge_work=charge_work)
    source, children, selection = _selected_fixture_fork(provider, charge_work)
    object.__setattr__(selection, "ordered_child_classes", (False, 1))
    with pytest.raises(ValueError, match="malformed FutureCID fields"):
        validate_selection_class_bindings(
            source, children, selection, provider, charge_work=charge_work
        )
    store.close()


def test_store_owner_name_collision_is_preflighted_before_registration() -> None:
    ledger = ResourceLedger()
    ledger.register(
        "comma-semantic-future-provider-workspace-2",
        "unrelated_owner",
    )
    before = ledger.owner_count

    with pytest.raises(ValueError, match="already registered"):
        future_provider.SemanticFutureProviderStore(ledger)

    assert ledger.owner_count == before
