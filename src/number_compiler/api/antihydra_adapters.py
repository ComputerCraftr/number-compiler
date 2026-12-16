"""Demanded CLI adapter for the Antihydra arithmetic and run observers."""

from __future__ import annotations

from dataclasses import asdict
from typing import TYPE_CHECKING

from number_compiler.api.antihydra_observation import (
    AntihydraArithmeticKind,
    AntihydraRunKind,
)
from number_compiler.api.cli_types import AntihydraObservationOptions
from number_compiler.api.observation_adapters import (
    Packet,
    observation_options,
    publish_normalized_residue,
    publish_observation,
    publish_views,
)
from number_compiler.api.observation_types import ObservationId, OutputStatus
from number_compiler.api.observation_views import ObservationView as View
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.metric_keys.api import QUERY_OBSERVER_REUSES

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.number_api import ProjectedNumberTerm

_ARITHMETIC_KIND_BY_OBSERVATION = {
    ObservationId.ARITHMETIC_MAHLER: AntihydraArithmeticKind.MAHLER,
    ObservationId.ARITHMETIC_HENSEL: AntihydraArithmeticKind.HENSEL,
}
_ARITHMETIC_OBSERVATION_BY_KIND = {
    kind: observation for observation, kind in _ARITHMETIC_KIND_BY_OBSERVATION.items()
}
_RUN_KIND_BY_OBSERVATION = {
    ObservationId.TEMPORAL_CLOCK: AntihydraRunKind.CLOCK,
    ObservationId.ARITHMETIC_TWISTED: AntihydraRunKind.TWISTED,
    ObservationId.SPATIAL_TAPE: AntihydraRunKind.TAPE,
    ObservationId.TEMPORAL_SPACETIME: AntihydraRunKind.SPACETIME,
    ObservationId.ARITHMETIC_HASSE: AntihydraRunKind.HASSE,
    ObservationId.ARITHMETIC_TROPICAL: AntihydraRunKind.TROPICAL,
    ObservationId.ARITHMETIC_FACTOR: AntihydraRunKind.FACTOR,
}
_TAPE_OBSERVATIONS = frozenset(
    {ObservationId.ARITHMETIC_TWISTED, ObservationId.SPATIAL_TAPE}
)
_TAPE_AND_FACTOR_OBSERVATIONS = _TAPE_OBSERVATIONS | {ObservationId.ARITHMETIC_FACTOR}
_INDEPENDENT_OBSERVATIONS = {
    ObservationId.ARITHMETIC_RAW_SUFFIX,
    ObservationId.SAFETY_SEED_EXCLUSION,
    ObservationId.SAFETY_SEED_COUNT,
    ObservationId.SAFETY_SEED_RANGE,
    ObservationId.ARITHMETIC_CONTINUED_FRACTION,
    ObservationId.ARITHMETIC_GAIN_HASSE,
    ObservationId.SAFETY_CERTIFICATE,
}


def prepare_antihydra(context: QueryContext, term: ProjectedNumberTerm) -> None:
    if not context.request.observations.info:
        return
    options = observation_options(context, AntihydraObservationOptions)
    from number_compiler.api.number_api import AntihydraTermPayload

    if not isinstance(term.payload, AntihydraTermPayload):
        raise TypeError("Antihydra query published a foreign term payload")
    if ObservationId.ARITHMETIC_MAHLER in options.info:
        term.payload.term.prepare_mahler()


def admit_antihydra(context: QueryContext) -> None:
    from number_compiler.api.number_api import AntihydraTermPayload

    if context.request.family is not FamilyId.ANTIHYDRA:
        raise TypeError("Antihydra query received a foreign context")
    information = context.request.observations.info
    if ObservationId.ARITHMETIC_RAW_SUFFIX in information:
        options = observation_options(context, AntihydraObservationOptions)
        if (
            context.request.index < options.suffix_width
            or context.request.index.bit_length() > 4096
        ):
            raise ValueError(
                "raw suffix needs --nth >= --suffix-width and at most 4096 index bits"
            )
        # Two padded strings, four matrices and two four-bit carry ports.
        if 8 * options.suffix_width + 72 > context.request.presentation.max_output_bits:
            raise BudgetExhausted("raw suffix exceeds --max-output-bits")
    if (
        ObservationId.SAFETY_SEED_RANGE in information
        or ObservationId.SAFETY_SEED_EXCLUSION in information
        or ObservationId.SAFETY_SEED_COUNT in information
    ):
        options = observation_options(context, AntihydraObservationOptions)
        if (
            options.seed_bits is None
            or not options.seed_bits <= context.request.index <= 4096
        ):
            raise ValueError("seed range requires --seed-bits <= --nth <= 4096")
        if options.seed_bits > context.request.presentation.max_output_bits:
            raise BudgetExhausted("seed range exceeds --max-output-bits")
    if ObservationId.SAFETY_SEED_EXCLUSION in information:
        options = observation_options(context, AntihydraObservationOptions)
        if (
            options.seed_bits is None
            or options.seed_bits > 56
            or context.request.index > 90
            or not context.request.index <= options.exit_limit <= 190
        ):
            raise ValueError(
                "exclusion needs seed bits <= 56, depth <= 90 and depth <= exit limit <= 190"
            )
    if ObservationId.ARITHMETIC_BORROW_SPAN in information:
        options = observation_options(context, AntihydraObservationOptions)
        if context.request.index > 4096:
            raise ValueError("borrow span requires at most 4096 returns")
        if 7 * options.borrow_width + 2 > context.request.presentation.max_output_bits:
            raise BudgetExhausted("carry and borrow ports exceed --max-output-bits")
    if (
        context.request.presentation.no_value
        and information
        and _INDEPENDENT_OBSERVATIONS.issuperset(information)
    ):
        return
    term = context.raw_projected_term()
    if not isinstance(term.payload, AntihydraTermPayload):
        raise TypeError("Antihydra query published a foreign term payload")


def observe_antihydra(context: QueryContext, name: ObservationId) -> Packet:
    options = observation_options(context, AntihydraObservationOptions)
    if name is ObservationId.ARITHMETIC_RAW_SUFFIX:
        from .mahler_compact_observation import observe_raw_suffix

        return observe_raw_suffix(context, options)
    if name is ObservationId.SAFETY_SEED_EXCLUSION:
        from .mahler_compact_observation import observe_seed_exclusion

        return observe_seed_exclusion(context, options)
    if name is ObservationId.SAFETY_SEED_COUNT:
        from .mahler_compact_observation import observe_seed_count

        return observe_seed_count(context, options)
    if name is ObservationId.SAFETY_SEED_RANGE:
        from .mahler_compact_observation import observe_seed_range

        return observe_seed_range(context, options)
    if name is ObservationId.ARITHMETIC_GAIN_HASSE:
        from number_compiler.api.query_types import AntihydraTermQuery

        query = context.request.execution
        if type(query) is not AntihydraTermQuery:
            raise TypeError("gain coefficient received a foreign Antihydra query")
        coefficient = context.compiler.project_antihydra_gain_coefficient(
            query,
            options.gain_order,
            options.gain_bits,
            shifted=options.gain_coordinate == "excess",
            max_work=options.gain_max_work,
        )
        return publish_observation(
            context,
            name,
            {
                **asdict(coefficient),
                "order": options.gain_order,
                "precision_bits": options.gain_bits,
                "coordinate": options.gain_coordinate,
                "scale": "dyadic-numerator",
                "gain_point": 3,
            },
        )
    if name is ObservationId.ARITHMETIC_NORMALIZED_RESIDUE:
        from number_compiler.api.number_api import AntihydraTermPayload
        from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
            MahlerFixedOddHarmonicRing,
        )

        payload = context.term.payload
        if not isinstance(payload, AntihydraTermPayload):
            raise TypeError("Mahler normalized residue received a foreign source")
        source = payload.term.result().h - 1
        steps, bits = options.normalized_steps, options.normalized_bits
        residue = None
        if not steps:
            residue = source % (1 << bits)
        elif source % 2:
            ring = MahlerFixedOddHarmonicRing.from_source(source)
            if steps <= ring.defect_valuation:
                residue = ring.binary_residue_at(bits, steps)
        return publish_normalized_residue(
            context, residue, steps, bits, "centered-mahler"
        )
    if name is ObservationId.SAFETY_CERTIFICATE:
        from number_compiler.sequences.antihydra.physical_certificate import (
            registered_physical_result,
            verify_physical_file,
        )

        index = context.request.index
        path = options.physical_certificate
        physical_result = (
            registered_physical_result(index)
            if path is None
            else verify_physical_file(path, index)
        )
        certificate_packet: dict[str, object] = {
            "scope": "finite blank-derived literal execution",
            "physical_result_verified": physical_result is not None,
        }
        if physical_result is None:
            certificate_packet["status"] = OutputStatus.UNKNOWN.value
            certificate_packet["reason"] = (
                "no registered physical result for the requested index"
            )
        else:
            certificate_packet["certificate"] = asdict(physical_result)
        return publish_observation(context, name, certificate_packet)
    if name is ObservationId.ARITHMETIC_CONTINUED_FRACTION:
        from number_compiler.api.mahler_compact_observation import (
            observe_continued_fraction,
        )

        return observe_continued_fraction(context, options)

    from number_compiler.api.number_api import AntihydraTermPayload

    alias = (
        ObservationId.ARITHMETIC_TWISTED
        if name is ObservationId.SPATIAL_TAPE
        and ObservationId.ARITHMETIC_TWISTED in options.info
        else ObservationId.SPATIAL_TAPE
        if name is ObservationId.ARITHMETIC_TWISTED
        and ObservationId.SPATIAL_TAPE in options.info
        else None
    )
    cached_alias = None if alias is None else context.cached_information(alias)
    if cached_alias is not None:
        payload = context.term.payload
        if not isinstance(payload, AntihydraTermPayload):
            raise TypeError("Antihydra query published a foreign term payload")
        payload.term.engine.count(QUERY_OBSERVER_REUSES)
        packet = dict(cached_alias)
        packet["kind"] = name.value
        return packet

    payload = context.term.payload
    if not isinstance(payload, AntihydraTermPayload):
        raise TypeError("Antihydra query published a foreign term payload")
    if name is ObservationId.ARITHMETIC_BORROW_SPAN:
        from .mahler_compact_observation import observe_borrow_span

        return observe_borrow_span(context, options, payload.term.result())
    if name is ObservationId.TEMPORAL_MACRO:
        from number_compiler.api.mahler_compact_observation import observe_powered_graph

        return observe_powered_graph(context, options, payload.term.result())
    if name is ObservationId.TEMPORAL_DIAGONAL_CARRY:
        from number_compiler.api.json_output import json_value
        from number_compiler.api.output_schema import AntihydraDiagonalPacket
        from number_compiler.hashlife.execution.dyadic_return_runs import (
            RunArithmeticWorkspace,
        )
        from number_compiler.sequences.antihydra.mahler_carry_quotient import (
            project_weighted_carry,
        )
        from number_compiler.sequences.antihydra.mahler_diagonal_carry import (
            MAX_DIAGONAL_COLUMNS,
        )

        result = payload.term.result()
        workspace = payload.term.arithmetic_image()
        scratch = RunArithmeticWorkspace.for_ledger(
            workspace.ledger, "antihydra_diagonal"
        )
        with scratch.scope():
            carry = project_weighted_carry(workspace, reserve_bits=scratch.require_bits)
            field = (
                carry.x15_morphism(reserve_bits=scratch.require_bits)
                .diagonal_tower()
                .packed_field(
                    options.width,
                    max_columns=MAX_DIAGONAL_COLUMNS,
                    max_observer_terms=options.max_observer_terms,
                    reserve_bits=scratch.require_bits,
                )
            )
            diagonal_packet: AntihydraDiagonalPacket = {
                "family": "antihydra",
                "kind": "temporal.diagonal-carry",
                "source_binding": result.source_binding,
                "requested_returns": result.returns,
                "endpoint": result.h,
                "clock_unit": "macro_returns_after_startup",
                "all_time_claim": False,
                "field": json_value(asdict(field)),
            }
            return publish_observation(
                context, name, diagonal_packet, coordinates=(("requested_returns",),)
            )
    if name in {
        ObservationId.SAFETY_LEDGER,
        ObservationId.ARITHMETIC_MODULAR,
    }:
        result = payload.term.result()
        centered_odd = (result.returns + result.balance) // 3
        value = (
            {
                "h": result.h,
                "ledger": result.balance,
                "minimum_ledger": result.minimum,
                "first_failure_index": result.first_failure_index,
                "centered_odd_events": centered_odd,
                "odd_a_steps": result.returns - centered_odd,
            }
            if name is ObservationId.SAFETY_LEDGER
            else {"h": result.h % options.modulus, "modulus": options.modulus}
        )
        packet = publish_observation(
            context,
            name,
            {
                "value": value,
                "scope": "total arithmetic iteration",
                "requested_returns": context.request.index,
                "completed_returns": result.returns,
                "nonhalting_certified": False,
            },
            coordinates=(("requested_returns",),),
        )
        if name is ObservationId.ARITHMETIC_MODULAR:
            return publish_views(context, name, {View.ENDPOINT_RESIDUE: packet})
        requested = context.views_for(name)
        views: dict[View, Packet] = {}
        if View.FINITE_GUARD in requested:
            projection = result.finite_safety_guard()
            views[View.FINITE_GUARD] = publish_observation(
                context,
                name,
                {
                    **asdict(projection),
                    "status": (
                        OutputStatus.AVAILABLE
                        if projection.complete
                        else OutputStatus.UNKNOWN
                    ).value,
                },
            )
        if View.FINITE_SAFETY in requested:
            from number_compiler.api.mahler_compact_observation import (
                observe_finite_safety,
            )

            safety = observe_finite_safety(context, options, result)
            views[View.FINITE_SAFETY] = safety
            packet["status"] = safety["status"]
        if views:
            packet["views"] = publish_views(context, name, views)["views"]
        return packet

    from number_compiler.api.antihydra_observation import (
        observe_arithmetic_many,
        observe_run,
        observe_tape_and_factor,
    )

    if (
        name in _TAPE_AND_FACTOR_OBSERVATIONS
        and ObservationId.ARITHMETIC_FACTOR in options.info
        and not _TAPE_OBSERVATIONS.isdisjoint(options.info)
    ):
        selected = tuple(
            requested
            for requested in options.info
            if requested in _TAPE_AND_FACTOR_OBSERVATIONS
        )
        shared = observe_tape_and_factor(
            payload.term.physical_run(),
            kinds=tuple(_RUN_KIND_BY_OBSERVATION[requested] for requested in selected),
            modulus=options.modulus,
            width=options.width,
            sign=options.sign,
        )
        tape_packets = {
            requested: publish_observation(
                context,
                requested,
                shared[_RUN_KIND_BY_OBSERVATION[requested]],
                coordinates=(("requested_returns",),),
            )
            for requested in selected
        }
        payload.term.engine.count(QUERY_OBSERVER_REUSES, len(tape_packets) - 1)
        context.remember_information_many(tape_packets)
        return tape_packets[name]

    if name in {
        ObservationId.ARITHMETIC_MAHLER,
        ObservationId.ARITHMETIC_HENSEL,
    }:
        if {
            ObservationId.ARITHMETIC_MAHLER,
            ObservationId.ARITHMETIC_HENSEL,
        }.issubset(options.info):
            packets = observe_arithmetic_many(
                payload.term.result(),
                kinds=(
                    AntihydraArithmeticKind.MAHLER,
                    AntihydraArithmeticKind.HENSEL,
                ),
                precision=options.precision,
                _include_metrics=False,
            )
            context.remember_information_many(
                {
                    _ARITHMETIC_OBSERVATION_BY_KIND[kind]: publish_observation(
                        context,
                        _ARITHMETIC_OBSERVATION_BY_KIND[kind],
                        packets[kind.value],
                        coordinates=(("requested_returns",),),
                    )
                    for kind in (
                        AntihydraArithmeticKind.MAHLER,
                        AntihydraArithmeticKind.HENSEL,
                    )
                }
            )
            cached_packet = context.cached_information(name)
            if cached_packet is None:
                raise RuntimeError("combined Antihydra observation was not retained")
            return cached_packet
        arithmetic_kind = _ARITHMETIC_KIND_BY_OBSERVATION[name]
        arithmetic_packet = observe_arithmetic_many(
            payload.term.result(),
            kinds=(arithmetic_kind,),
            precision=options.precision,
            _include_metrics=False,
        )[arithmetic_kind.value]
        return publish_observation(
            context,
            name,
            arithmetic_packet,
            coordinates=(("requested_returns",),),
        )

    run_kind = _RUN_KIND_BY_OBSERVATION.get(name)
    if run_kind is None:
        raise ValueError("observation has no Antihydra run handler")
    run_packet = observe_run(
        payload.term.physical_run(),
        kind=run_kind,
        modulus=options.modulus,
        width=options.width,
        sign=options.sign,
        precision=options.precision,
        time_width=options.time_width,
        time_sign=options.time_sign,
        max_observer_terms=options.max_observer_terms,
        _include_metrics=False,
    )
    return publish_observation(
        context, name, run_packet, coordinates=(("requested_returns",),)
    )


__all__ = ["observe_antihydra", "prepare_antihydra"]
