"""Dormant ledger-scoped admission for a reviewed rank-free Future export.

The registration is deliberately empty until the closed release theorem and
its exact native bytes are reviewed together. Candidate parsing by itself
never issues a lease.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from importlib.resources import as_file, files
from threading import RLock
from types import MappingProxyType
from typing import Final

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.comma.future_artifact import FUTURE_PROVIDER_ASSET
from number_compiler.sequences.comma.future_codec_common import MAX_CANDIDATE_BYTES
from number_compiler.sequences.comma.future_live_graph import (
    ParsedLiveGraph,
    parse_live_graph_payload,
)
from number_compiler.sequences.comma.future_source_mdd import SourceBranch
from number_compiler.sequences.comma.kernel_admission import (
    KERNEL_RELEASE_SCOPE,
    KernelInstanceAdmission,
    valid_artifact_digest,
)
from number_compiler.sequences.comma.physical_nth_candidate import source20_from_graph
from number_compiler.sequences.comma.physical_writer_candidate import (
    PhysicalFragment,
)

V4_RELEASE_SESSION_ID: Final = "Comma_Symbolic_Release_Instance"
V4_RELEASE_THEOREM_ID: Final = (
    "Comma_Rankfree_Release.comma_semantic_producer_global_live_release_contract"
)
V4_RELEASE_CONTRACT_ID: Final = "comma-semantic-producer-global-release-v4"
V4_RELEASE_CLAIMS: Final = frozenset(
    {
        "b32-exact-first-stop-within-thirty-two-decades",
        "complete-source-map",
        "semantic-control-equality",
        "ordered-child-equality",
        "rank-independent-liveness",
        "physical-writer-point-and-prefix-refinement",
        "global-decimal-roots-have-infinite-path-iff-20",
        "source20-first-child-19999999999-at-path-index-412987859",
        "all-source20-infinite-paths-agree-at-every-index",
        "positive-infinite-start-is-at-least-20",
    }
)

# Populating this requires the checked v4 session, theorem, contract, claim set
# and exact export digest to be reviewed as a single release change.
_REGISTERED_V4_RELEASES: Final[Mapping[str, KernelInstanceAdmission]] = (
    MappingProxyType({})
)


def registered_v4_release() -> KernelInstanceAdmission | None:
    """Read one exact immutable registration without opening package data."""
    registry = _REGISTERED_V4_RELEASES
    if type(registry) is not MappingProxyType:
        raise PermissionError("rank-free Future registry is not immutable")
    if not registry:
        return None
    if len(registry) != 1:
        raise PermissionError("rank-free Future registry must contain one release")
    digest, admission = next(iter(registry.items()))
    if (
        type(admission) is not KernelInstanceAdmission
        or not valid_artifact_digest(digest)
        or type(admission.artifact_sha256) is not str
        or admission.artifact_sha256 != digest
        or type(admission.scope) is not str
        or admission.scope != KERNEL_RELEASE_SCOPE
        or any(
            type(value) is not str or not value
            for value in (
                admission.instance_id,
                admission.theorem_id,
                admission.contract_id,
            )
        )
        or admission.instance_id != V4_RELEASE_SESSION_ID
        or admission.theorem_id != V4_RELEASE_THEOREM_ID
        or admission.contract_id != V4_RELEASE_CONTRACT_ID
        or type(admission.claims) is not frozenset
        or any(type(claim) is not str for claim in admission.claims)
        or admission.claims != V4_RELEASE_CLAIMS
    ):
        raise PermissionError("rank-free Future registration is invalid")
    return admission


def _admission_signature(admission: KernelInstanceAdmission) -> tuple[object, ...]:
    return (
        admission.artifact_sha256,
        admission.instance_id,
        admission.theorem_id,
        admission.contract_id,
        admission.claims,
        admission.scope,
    )


class RankFreeFutureStore:
    """Own one admitted graph and its ledger reservation for a query owner."""

    def __init__(self, ledger: ResourceLedger) -> None:
        if type(ledger) is not ResourceLedger:
            raise TypeError("rank-free Future store requires its exact resource ledger")
        self._ledger = ledger
        self._owner = ledger.register("rank-free-future", "comma_future_provider")
        self._lock = RLock()
        self._reservation: LedgerReservation | None = None
        self._graph: ParsedLiveGraph | None = None
        self._admission: tuple[object, ...] | None = None
        self._closed = False
        self._loading = False

    @property
    def resource_ledger(self) -> ResourceLedger:
        """Expose the ledger that scopes leases issued by this store."""
        return self._ledger

    def load_registered(
        self, *, charge_work: Callable[[int], None]
    ) -> RankFreeFutureLease:
        """Load once only after registry, digest and canonical schema all agree."""
        if not callable(charge_work):
            raise TypeError("rank-free Future admission needs a work charger")
        with self._lock:
            if self._closed:
                raise RuntimeError("rank-free Future store is closed")
            if self._loading:
                raise PermissionError("rank-free Future load is already active")
            self._loading = True
            try:
                admission = registered_v4_release()
                if admission is None:
                    raise PermissionError("no rank-free Future release is registered")
                signature = _admission_signature(admission)
                if self._graph is not None:
                    if self._admission != signature:
                        raise PermissionError("rank-free Future registration changed")
                    return RankFreeFutureLease(self, _LEASE_SEAL)
                resource = files("number_compiler").joinpath(
                    "kernels", FUTURE_PROVIDER_ASSET
                )
                with as_file(resource) as path, path.open("rb") as stream:
                    payload = stream.read(MAX_CANDIDATE_BYTES + 1)
                if len(payload) > MAX_CANDIDATE_BYTES:
                    raise ValueError("rank-free Future asset exceeds its byte limit")
                from hashlib import sha256

                if sha256(payload).hexdigest() != admission.artifact_sha256:
                    raise PermissionError(
                        "rank-free Future asset differs from registration"
                    )
                reservation = LedgerReservation(self._ledger, self._owner)
                snapshot_nodes = 0

                def reserve_snapshot(amount: int) -> None:
                    nonlocal snapshot_nodes
                    reservation.reserve(nodes=amount)
                    snapshot_nodes += amount

                try:
                    graph = parse_live_graph_payload(
                        payload, charge_work=charge_work, reserve_nodes=reserve_snapshot
                    )
                    if graph.artifact_sha256 != admission.artifact_sha256:
                        raise PermissionError(
                            "rank-free Future canonical digest changed"
                        )
                    refreshed = registered_v4_release()
                    if (
                        self._closed
                        or refreshed is None
                        or _admission_signature(refreshed) != signature
                    ):
                        raise PermissionError(
                            "rank-free Future registration changed during load"
                        )
                    # Retain the complete immutable table and each MDD edge. The
                    # decoded snapshot stays charged until this reservation succeeds.
                    retained_nodes = (
                        8 + 4 * len(graph.rows) + 2 * len(graph.source_classes.nodes)
                    )
                    retained_nodes += sum(
                        len(node.children)
                        for node in graph.source_classes.nodes
                        if isinstance(node, SourceBranch)
                    )
                    reservation.reserve(entries=1, nodes=retained_nodes)
                    reservation.release(nodes=snapshot_nodes)
                except BaseException:
                    reservation.close()
                    raise
                self._graph = graph
                self._admission = signature
                self._reservation = reservation
                return RankFreeFutureLease(self, _LEASE_SEAL)
            finally:
                self._loading = False

    def require_active(self) -> None:
        with self._lock:
            if self._closed or self._graph is None or self._admission is None:
                raise PermissionError("rank-free Future store has no active admission")
            current = registered_v4_release()
            if current is None or _admission_signature(current) != self._admission:
                raise PermissionError("rank-free Future registration changed")

    def nth(
        self,
        index: int,
        *,
        charge_work: Callable[[int], None],
        charge_bits: Callable[[int], None],
        visit: Callable[[PhysicalFragment | None, int], None] | None = None,
        observe_stop: Callable[[int, int, int, int, int, int, int], None] | None = None,
    ) -> int:
        """Use the retained graph for one zero-based source-20 cut."""
        if type(index) is not int or index < 0:
            raise ValueError("rank-free Future index must be a nonnegative integer")
        if not callable(charge_work) or not callable(charge_bits):
            raise TypeError("rank-free Future query needs work and bit chargers")
        with self._lock:
            graph, admission = self._graph, self._admission
            if self._closed or graph is None or admission is None:
                raise PermissionError("rank-free Future store has no active admission")
            current = registered_v4_release()
            if current is None or _admission_signature(current) != admission:
                raise PermissionError("rank-free Future registration changed")
            value = source20_from_graph(
                graph, index, charge_work, charge_bits, visit, observe_stop
            )
            current = registered_v4_release()
            if (
                self._closed
                or self._graph is not graph
                or current is None
                or _admission_signature(current) != admission
            ):
                raise PermissionError("rank-free Future admission changed during query")
            return value

    def close(self) -> None:
        """Revoke the graph and release its retained ledger reservation."""
        with self._lock:
            if self._closed:
                return
            self._closed = True
            self._graph = None
            self._admission = None
            reservation, self._reservation = self._reservation, None
            if reservation is not None:
                reservation.close()


_LEASE_SEAL = object()


class RankFreeFutureLease:
    """Revocable query capability tied to the store's resource ledger."""

    def __init__(self, store: RankFreeFutureStore, seal: object) -> None:
        if seal is not _LEASE_SEAL or type(store) is not RankFreeFutureStore:
            raise PermissionError("rank-free Future leases are issued by the store")
        self._store = store

    @property
    def resource_ledger(self) -> ResourceLedger:
        return self._store.resource_ledger

    def require_active(self) -> None:
        """Check registration and lifetime before using retained results."""
        self._store.require_active()

    def nth(
        self,
        index: int,
        *,
        charge_work: Callable[[int], None],
        charge_bits: Callable[[int], None],
        visit: Callable[[PhysicalFragment | None, int], None] | None = None,
        observe_stop: Callable[[int, int, int, int, int, int, int], None] | None = None,
    ) -> int:
        return self._store.nth(
            index,
            charge_work=charge_work,
            charge_bits=charge_bits,
            visit=visit,
            observe_stop=observe_stop,
        )
