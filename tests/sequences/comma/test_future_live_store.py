"""Rank-free admission is distinct from untrusted graph parsing."""

from collections.abc import Mapping
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from types import MappingProxyType

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.comma import future_live_store
from number_compiler.sequences.comma.artifact_json import (
    canonical_json_bytes,
)
from number_compiler.sequences.comma.future_artifact import FUTURE_PROVIDER_ASSET
from number_compiler.sequences.comma.future_authority import (
    GLOBAL_RELEASE_CONTRACT_ID,
    GLOBAL_RELEASE_SESSION_ID,
    GLOBAL_RELEASE_THEOREM_ID,
)
from number_compiler.sequences.comma.future_codec_common import (
    FUTURE_SOURCE_UNIVERSE,
)
from number_compiler.sequences.comma.future_live_graph import (
    LIVE_GRAPH_AUTHORITY,
    LIVE_GRAPH_FORMAT,
    parse_live_graph_payload,
)
from number_compiler.sequences.comma.kernel_admission import KernelInstanceAdmission


def candidate_payload() -> bytes:
    roots = [2] * 16
    roots[0], roots[5] = 0, 1
    return canonical_json_bytes(
        {
            "format": LIVE_GRAPH_FORMAT,
            "authority": LIVE_GRAPH_AUTHORITY,
            "state_universe": FUTURE_SOURCE_UNIVERSE,
            "source_radices": [3, 4, 7, 11],
            "source_roots": roots,
            "source_nodes": [[0], [1], [2]],
            "controls": [["fork", 7], ["fork", 2], ["landmine", None]],
            "ordered_children": [[1, 2], [0, 2], [None, None]],
            "live_classes": [True, True, False],
        }
    )


def register_candidate(
    monkeypatch: pytest.MonkeyPatch, root: Path, payload: bytes
) -> None:
    kernels = root / "kernels"
    kernels.mkdir()
    (kernels / FUTURE_PROVIDER_ASSET).write_bytes(payload)
    digest = sha256(payload).hexdigest()
    admission = KernelInstanceAdmission(
        digest,
        future_live_store.V4_RELEASE_SESSION_ID,
        future_live_store.V4_RELEASE_THEOREM_ID,
        future_live_store.V4_RELEASE_CONTRACT_ID,
        future_live_store.V4_RELEASE_CLAIMS,
        "kernel-release",
    )
    monkeypatch.setattr(
        future_live_store,
        "_REGISTERED_V4_RELEASES",
        MappingProxyType({digest: admission}),
    )

    def resolve_package(_name: str) -> Path:
        return root

    monkeypatch.setattr(future_live_store, "files", resolve_package)


def empty_release_registry() -> Mapping[str, KernelInstanceAdmission]:
    registry: dict[str, KernelInstanceAdmission] = {}
    return MappingProxyType(registry)


def test_empty_registration_refuses_before_resolving_package(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_name: str) -> Path:
        raise AssertionError("package data must remain unopened")

    monkeypatch.setattr(future_live_store, "files", forbidden)
    store = future_live_store.RankFreeFutureStore(ResourceLedger())
    with pytest.raises(PermissionError, match="no rank-free"):
        store.load_registered(charge_work=lambda _: None)
    store.close()


@pytest.mark.parametrize(
    "identity_fault",
    (
        "session",
        "theorem",
        "contract",
        "claims_missing",
        "claims_extra",
        "scope",
        "digest",
    ),
)
def test_wrong_release_identity_is_rejected_before_opening_asset(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, identity_fault: str
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    admission = future_live_store.registered_v4_release()
    assert admission is not None
    if identity_fault == "session":
        wrong = replace(admission, instance_id=GLOBAL_RELEASE_SESSION_ID)
    elif identity_fault == "theorem":
        wrong = replace(admission, theorem_id=GLOBAL_RELEASE_THEOREM_ID)
    elif identity_fault == "contract":
        wrong = replace(admission, contract_id=GLOBAL_RELEASE_CONTRACT_ID)
    elif identity_fault == "claims_missing":
        wrong = replace(admission, claims=frozenset())
    elif identity_fault == "claims_extra":
        wrong = replace(admission, claims=admission.claims | {"unproved-extra-claim"})
    elif identity_fault == "scope":
        wrong = replace(admission, scope="test-fixture")
    elif identity_fault == "digest":
        wrong = replace(admission, artifact_sha256="0" * 64)
    else:
        raise AssertionError(f"unexpected identity fault: {identity_fault}")
    monkeypatch.setattr(
        future_live_store,
        "_REGISTERED_V4_RELEASES",
        MappingProxyType({admission.artifact_sha256: wrong}),
    )

    def forbidden(_name: str) -> Path:
        raise AssertionError("invalid identity must be refused before package access")

    monkeypatch.setattr(future_live_store, "files", forbidden)
    store = future_live_store.RankFreeFutureStore(ResourceLedger())
    with pytest.raises(PermissionError, match="registration is invalid"):
        store.load_registered(charge_work=lambda _: None)
    store.close()


def test_registered_bytes_parse_once_and_are_revoked(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    original = parse_live_graph_payload
    calls = 0

    def parse(*args: object, **kwargs: object) -> object:
        nonlocal calls
        calls += 1
        return original(*args, **kwargs)  # type: ignore[arg-type]

    monkeypatch.setattr(future_live_store, "parse_live_graph_payload", parse)
    store = future_live_store.RankFreeFutureStore(ResourceLedger())
    lease = store.load_registered(charge_work=lambda _: None)
    store.load_registered(charge_work=lambda _: None)
    assert lease.nth(0, charge_work=lambda _: None, charge_bits=lambda _: None) == 20
    assert lease.nth(1, charge_work=lambda _: None, charge_bits=lambda _: None) == 22
    assert calls == 1
    store.close()
    with pytest.raises(PermissionError, match="no active admission"):
        lease.nth(0, charge_work=lambda _: None, charge_bits=lambda _: None)


def test_changed_bytes_and_registry_are_refused(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    (tmp_path / "kernels" / FUTURE_PROVIDER_ASSET).write_bytes(b"changed")
    store = future_live_store.RankFreeFutureStore(ResourceLedger())
    with pytest.raises(PermissionError, match="differs from registration"):
        store.load_registered(charge_work=lambda _: None)
    store.close()


def test_budget_refusal_releases_workspace(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    ledger = ResourceLedger(max_nodes=1)
    store = future_live_store.RankFreeFutureStore(ledger)
    with pytest.raises(BlockContextBudgetExceeded):
        store.load_registered(charge_work=lambda _: None)
    assert ledger.nodes == 0
    assert ledger.entries == 0
    store.close()


def test_registration_change_revokes_existing_lease(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    store = future_live_store.RankFreeFutureStore(ResourceLedger())
    lease = store.load_registered(charge_work=lambda _: None)
    monkeypatch.setattr(
        future_live_store, "_REGISTERED_V4_RELEASES", empty_release_registry()
    )
    with pytest.raises(PermissionError, match="registration changed"):
        lease.nth(0, charge_work=lambda _: None, charge_bits=lambda _: None)
    store.close()


def test_reentrant_load_is_refused_without_leaking_reservations(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    ledger = ResourceLedger()
    store = future_live_store.RankFreeFutureStore(ledger)
    attempted = False

    def charge(_amount: int) -> None:
        nonlocal attempted
        if not attempted:
            attempted = True
            with pytest.raises(PermissionError, match="load is already active"):
                store.load_registered(charge_work=lambda _: None)

    lease = store.load_registered(charge_work=charge)
    assert attempted
    assert lease.nth(0, charge_work=lambda _: None, charge_bits=lambda _: None) == 20
    store.close()
    assert ledger.nodes == 0
    assert ledger.entries == 0


def test_close_during_load_rolls_back_reservation(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    register_candidate(monkeypatch, tmp_path, candidate_payload())
    ledger = ResourceLedger()
    store = future_live_store.RankFreeFutureStore(ledger)

    def charge(_amount: int) -> None:
        store.close()

    with pytest.raises(PermissionError, match="registration changed during load"):
        store.load_registered(charge_work=charge)
    assert ledger.nodes == 0
    assert ledger.entries == 0
