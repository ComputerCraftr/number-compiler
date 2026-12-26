"""One query owner for a typed term and its explicitly requested observations."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from typing import TYPE_CHECKING

from number_compiler.api.cli_render import metrics_json
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.json_output import json_integers
from number_compiler.api.number_api import NumberCompiler, ProjectedNumberTerm
from number_compiler.api.observation_types import (
    ObservationCategory,
    ObservationId,
    OutputStatus,
    SelectorId,
    output_status,
)
from number_compiler.api.observation_views import ObservationView
from number_compiler.api.output_schema import JsonValue
from number_compiler.api.query_types import is_term_query
from number_compiler.api.registry_adapters import resolve_observation_adapter
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm

if TYPE_CHECKING:
    from types import TracebackType

    from number_compiler.api.cylinder_observation import CollatzObservationContext
    from number_compiler.api.registry_adapters import ResolvedObservationAdapter
    from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
    from number_compiler.sequences.collatz.carry_boundary.parity_carry_tape_actions import (
        LedgeredParityTapeActions,
    )
    from number_compiler.sequences.double_reverse.temporal_residue_quotient import (
        CertifiedResidueTemporalAction,
    )
    from number_compiler.sequences.double_reverse.temporal_seed_morphism import (
        CertifiedSeedOrbitMorphism,
    )


class QueryContext:
    """Memoize only work owned by one already-validated public query."""

    def __init__(self, request: QueryRequest, compiler: NumberCompiler) -> None:
        self.request = request
        self.compiler = compiler
        # Do not import even the selected family's observer module until a
        # detailed observation is actually demanded. In particular, the
        # temporal summary is a snapshot of the query request, not an observer
        # initialization hook.
        self._observer: ResolvedObservationAdapter | None = None
        self._raw_term: ProjectedNumberTerm | None = None
        self._term_prepared = False
        self._observation_extents_admitted = False
        self._events: CollatzObservationContext | None = None
        self._special: dict[str, object] | None = None
        self._info: dict[ObservationId, dict[str, JsonValue]] = {}
        self._double_reverse_morphism: CertifiedSeedOrbitMorphism | None = None
        self._double_reverse_residue: (
            tuple[int, CertifiedResidueTemporalAction] | None
        ) = None
        self._matrix_observation: dict[str, object] | None = None
        self.unresolved_boundary: UnresolvedSequenceTerm | None = None
        self._parity_actions: LedgeredParityTapeActions | None = None
        self._observation_storage: list[LedgerReservation] | None = None
        self._closed = False

    def _require_open(self) -> None:
        if self._closed:
            raise RuntimeError("query context has been closed")

    def collatz_parity_actions(
        self, ledger: ResourceLedger
    ) -> LedgeredParityTapeActions:
        """Own one lazily demanded parity cache on the selected term's ledger."""
        self._require_open()
        from number_compiler.api.number_api import PoweredCollatzTermPayload
        from number_compiler.sequences.collatz.carry_boundary.parity_carry_tape_actions import (
            LedgeredParityTapeActions,
        )

        payload = self.raw_projected_term().payload
        if (
            not isinstance(payload, PoweredCollatzTermPayload)
            or payload.term.resource_ledger is not ledger
        ):
            raise ValueError("parity cache requires the selected Collatz source ledger")
        if self._parity_actions is None:
            self._parity_actions = LedgeredParityTapeActions(ledger)
        return self._parity_actions

    def close(self) -> None:
        """Revoke query-owned actions; failed cleanup remains retryable."""
        self._closed = True
        self._double_reverse_morphism = None
        self._double_reverse_residue = None
        if self._observation_storage is None:
            self._close_parity_actions()
        else:
            from number_compiler.resources.lifecycle import cleanup_all

            cleanup_all((self._close_observation_storage, self._close_parity_actions))

    def _close_parity_actions(self) -> None:
        if self._parity_actions is not None:
            self._parity_actions.dispose()
            self._parity_actions = None

    def _close_observation_storage(self) -> None:
        from number_compiler.resources.lifecycle import cleanup_all

        if self._observation_storage is not None:
            cleanup_all(reservation.retire for reservation in self._observation_storage)
            self._observation_storage = None

    def reserve_observation_storage(self, ledger: ResourceLedger, nodes: int) -> None:
        """Keep a completed packet's storage charged through the query scope."""
        from number_compiler.resources.ledger import LedgerReservation
        from number_compiler.resources.lifecycle import cleanup_on_error

        self._require_open()
        owner = ledger.register("observation-packet", "observer-output")
        if self._observation_storage is None:
            self._observation_storage = []
        reservation = LedgerReservation(ledger, owner)
        with cleanup_on_error(reservation.retire):
            self._observation_storage.append(reservation)
            reservation.reserve(nodes=nodes)

    def __enter__(self) -> QueryContext:
        self._require_open()
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        traceback: TracebackType | None,
    ) -> None:
        self.close()

    def _detailed_observation_names(self) -> tuple[ObservationId, ...]:
        return tuple(
            name
            for name in self.request.observations.info
            if name not in {ObservationId.METRICS, ObservationId.TEMPORAL}
        )

    def _adapter_observation_names(self) -> tuple[ObservationId, ...]:
        return tuple(
            name
            for name in self.request.observations.info
            if name is not ObservationId.TEMPORAL
        )

    def _observation_adapter(self) -> ResolvedObservationAdapter:
        if self._observer is None:
            requested = self._adapter_observation_names()
            if not requested:
                raise RuntimeError("no detailed observation adapter is demanded")
            self._observer = resolve_observation_adapter(
                self.request.family, requested[0]
            )
        return self._observer

    def admit_observation_extents(self) -> None:
        """Admit observer-specific extents before rendering or observation."""
        self._require_open()
        if self._observation_extents_admitted:
            return
        if self._adapter_observation_names():
            self._observation_adapter().admit(self)
        self._observation_extents_admitted = True

    def raw_projected_term(self) -> ProjectedNumberTerm:
        """Return the projected occurrence without preparing demanded observers."""
        self._require_open()
        if self.request.selector is not SelectorId.NTH:
            raise ValueError(
                "event/certificate requests do not select an ordinary term"
            )
        if self._raw_term is None:
            execution = self.request.execution
            if not is_term_query(execution):
                raise ValueError(
                    "event/certificate requests do not select an ordinary term"
                )
            self._raw_term = self.compiler.project(execution)
        return self._raw_term

    @property
    def term(self) -> ProjectedNumberTerm:
        if self.request.selector is not SelectorId.NTH:
            raise ValueError(
                "event/certificate requests do not select an ordinary term"
            )
        self.admit_observation_extents()
        term = self.raw_projected_term()
        if not self._term_prepared and self._detailed_observation_names():
            self._observation_adapter().prepare(self, term)
            self._term_prepared = True
        return term

    def information(self) -> dict[str, dict[str, JsonValue]]:
        """Evaluate demanded observers once and report metrics last."""
        self._require_open()
        requested_info = self.request.observations.info
        # A source-certified seed-orbit observer may authorize a longer exact
        # prefix than older 32-tick observations.  Issue that same-source
        # certificate first so requested observers do not depend on --info
        # command-line order.  Output still follows requested_info below.
        if (
            ObservationView.SOURCE_ACTION in self.request.views
            and ObservationId.TEMPORAL_CLOSED_FORM in requested_info
            and ObservationId.TEMPORAL_CLOSED_FORM not in self._info
        ):
            self._info[ObservationId.TEMPORAL_CLOSED_FORM] = self._observe(
                ObservationId.TEMPORAL_CLOSED_FORM
            )
        for name in requested_info:
            if name is ObservationId.METRICS or name in self._info:
                continue
            self._info[name] = (
                self._temporal_summary()
                if name is ObservationId.TEMPORAL
                else self._observe(name)
            )

        index_exponent = self.request.presentation.index.exponent
        if (
            ObservationId.METRICS in requested_info
            and ObservationId.METRICS not in self._info
        ):
            metrics: dict[str, object]
            if (
                self.request.family is FamilyId.PRIME
                and self.request.presentation.no_value
                and self._raw_term is None
            ):
                # Prime projection selects the exact value. A report of an
                # unperformed request must not run selection just to count it.
                from number_compiler.resources.temporal_diagnostic_records import (
                    METRICS_SCHEMA_VERSION,
                )

                metrics = {
                    "schema_version": METRICS_SCHEMA_VERSION,
                    "status": OutputStatus.SNAPSHOT.value,
                    "metrics_scope": "query_snapshot_only",
                    "execution_metrics_scope": "not_requested",
                }
            elif index_exponent is None:
                metrics = metrics_json(self.term)
            else:
                presentation_index: dict[str, int | str] = {
                    "encoding": "power10",
                    "exponent": index_exponent,
                }
                metrics = metrics_json(
                    self.term,
                    coordinate=(
                        self.request.index,
                        f"(10**{index_exponent})",
                        presentation_index,
                    ),
                )
            from number_compiler.api.observation_adapters import publish_observation

            self._info[ObservationId.METRICS] = publish_observation(
                self, ObservationId.METRICS, metrics
            )

        for name, packet in self._info.items():
            raw_status = packet.get("status")
            if not isinstance(raw_status, str):
                raise TypeError("observation status must be a declared string")
            output_status(raw_status)
            expected = {
                "family": self.request.family.value,
                "kind": name.value,
                "index": self.request.presentation_index,
                "index_unit": self.request.index_unit.value,
            }
            if any(packet.get(key) != value for key, value in expected.items()):
                raise ValueError("observation metadata does not match its query")
        return {name.value: self._info[name] for name in requested_info}

    def remember_double_reverse_morphism(
        self, morphism: CertifiedSeedOrbitMorphism
    ) -> None:
        self._require_open()
        from number_compiler.api.reverse_payloads import DoubleReverseTermPayload

        payload = self.term.payload
        authority = morphism.validate_source_authority()
        if (
            not isinstance(payload, DoubleReverseTermPayload)
            or authority.arena is not payload.term.source_arena
            or morphism.physical_interval[1]
            not in (payload.term.generation, payload.term.generation - 1)
        ):
            raise ValueError(
                "morphism differs from the selected 2rev10 source or generation"
            )
        self._double_reverse_morphism = morphism

    def double_reverse_morphism(self) -> CertifiedSeedOrbitMorphism | None:
        self._require_open()
        return self._double_reverse_morphism

    def double_reverse_residue(self) -> tuple[int, CertifiedResidueTemporalAction]:
        self._require_open()
        from number_compiler.api.reverse_payloads import DoubleReverseTermPayload

        payload = self.term.payload
        if not isinstance(payload, DoubleReverseTermPayload):
            raise TypeError("residue action requires the selected 2rev10 owner")
        if self._double_reverse_residue is None:
            morphism = self._double_reverse_morphism
            if (
                morphism is not None
                and morphism.physical_interval[1] == payload.term.generation
            ):
                self._double_reverse_residue = (
                    morphism.physical_prefix,
                    morphism.issued_residue_projection(),
                )
            else:
                self._double_reverse_residue = payload.term.temporal_residue_quotient()
        self._double_reverse_residue[1].validate_source_authority()
        return self._double_reverse_residue

    def views_for(self, name: ObservationId) -> tuple[ObservationView, ...]:
        return tuple(view for view in self.request.views if view.category is name)

    def _observe(self, name: ObservationId) -> dict[str, JsonValue]:
        if name in {ObservationId.TEMPORAL_MATRIX, ObservationId.TEMPORAL_MATRIX_TRACE}:
            from number_compiler.api.matrix_observation import observe_matrix

            return observe_matrix(self, name)
        if name is ObservationId.TEMPORAL_SCC:
            from number_compiler.api.observation_adapters import publish_observation
            from number_compiler.api.scc_observation import observation

            return publish_observation(self, name, observation(self))
        return self._observation_adapter().observe(self, name)

    def memoized_matrix_observation(
        self, build: Callable[[], dict[str, object]]
    ) -> dict[str, object]:
        """Build one demanded matrix packet at most once for this query."""
        self._require_open()
        if self._matrix_observation is None:
            self._matrix_observation = build()
        return self._matrix_observation

    def memoized_collatz_context(
        self,
        binding: tuple[int, int, int, int],
        build: Callable[[], CollatzObservationContext],
    ) -> CollatzObservationContext:
        """Reuse only an observer context bound to the exact event request."""
        self._require_open()
        if self._events is None:
            self._events = build()
        if self._events.binding != binding:
            raise ValueError("event observer context belongs to another request")
        return self._events

    def cached_special_packet(
        self, build: Callable[[], dict[str, object]]
    ) -> dict[str, object]:
        """Resolve the selected special-number result once per query."""
        self._require_open()
        if self._special is None:
            self._special = build()
        return self._special

    def cached_information(self, name: ObservationId) -> dict[str, JsonValue] | None:
        self._require_open()
        return self._info.get(name)

    def remember_information(
        self, name: ObservationId, packet: dict[str, JsonValue]
    ) -> None:
        self._require_open()
        self._info[name] = packet

    def remember_information_many(
        self, packets: Mapping[ObservationId, dict[str, JsonValue]]
    ) -> None:
        self._require_open()
        self._info.update(packets)

    def _temporal_summary(self) -> dict[str, JsonValue]:
        """Read request coordinates and any already-published projection metadata."""
        from number_compiler.api.family_registry import family_spec

        spec = family_spec(self.request.family)
        selector = self.request.selector
        details = tuple(
            item.identifier.value
            for item in spec.observation_specs
            if selector in item.selectors
            and item.identifier is not ObservationId.TEMPORAL
            and item.category is ObservationCategory.TEMPORAL
        )
        term = self._raw_term
        width: JsonValue = None
        if term is not None and term.metrics.width is not None:
            from number_compiler.arithmetic.fields.symbolic_extent import (
                extent_json_value,
            )

            width = json_integers({"width": extent_json_value(term.metrics.width)})[
                "width"
            ]
        return {
            "family": self.request.family.value,
            "kind": ObservationId.TEMPORAL.value,
            "index": self.request.presentation_index,
            "index_unit": self.request.index_unit.value,
            "status": OutputStatus.SNAPSHOT.value,
            "clocks": {
                "requested": {
                    "value": self.request.presentation_index,
                    "unit": self.request.index_unit.value,
                    "source": "request_coordinate",
                }
            },
            "available_details": details,
            "measurements": {
                "projection_width": width,
                "projection_published": term is not None,
            },
            "scope": "query_snapshot_only",
        }


def information_unresolved(info: dict[str, dict[str, JsonValue]]) -> bool:
    return any(
        isinstance(packet.get("status"), str)
        and packet["status"] in {OutputStatus.UNKNOWN, OutputStatus.UNAVAILABLE}
        for packet in info.values()
    )


__all__ = ["QueryContext", "information_unresolved"]
