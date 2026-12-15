"""Serialize demanded finite Mahler actions through the family registry."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.api.json_output import is_object_sequence, is_string_object_mapping
from number_compiler.api.observation_adapters import (
    Packet,
    publish_observation,
    publish_views,
)
from number_compiler.api.observation_types import ObservationId
from number_compiler.api.observation_views import ObservationView
from number_compiler.resources.ledger import ResourceLedger

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.cli_types import AntihydraObservationOptions
    from number_compiler.sequences.antihydra.runtime import ArithmeticResult


def observe_finite_safety(
    context: QueryContext,
    options: AntihydraObservationOptions,
    result: ArithmeticResult,
) -> Packet:
    from number_compiler.sequences.antihydra.mahler_finite_safety import finite_safety

    horizon, tail = options.safety_horizon, options.fractional_tail
    if horizon is None or tail is None:
        raise ValueError(
            "finite safety requires a horizon and an exact fractional tail"
        )
    return publish_observation(
        context,
        ObservationId.SAFETY_LEDGER,
        {
            **finite_safety(result, tail, horizon),
            "source_binding": result.source_binding,
            "centered_source": result.h - 1,
            "initial_fraction": str(tail),
            "physical_continuation_authorized": False,
        },
    )


def observe_powered_graph(
    context: QueryContext,
    options: AntihydraObservationOptions,
    result: ArithmeticResult,
) -> Packet:
    from number_compiler.sequences.antihydra.mahler_powered_graph import (
        finite_graph_path,
        powered_graph,
    )

    copies, tail = options.temporal_macro_copies, options.fractional_tail
    if copies is None or tail is None:
        raise ValueError(
            "graph action requires repeated copies and an exact fractional tail"
        )
    name = ObservationId.TEMPORAL_MACRO
    packets: dict[ObservationView, Packet] = {}
    requested = context.views_for(name)
    if ObservationView.GRAPH_ACTION in requested:
        packets[ObservationView.GRAPH_ACTION] = publish_observation(
            context, name, powered_graph(result, tail, copies)
        )
    if ObservationView.GRAPH_PATH in requested:
        packets[ObservationView.GRAPH_PATH] = publish_observation(
            context, name, finite_graph_path(result, tail, copies)
        )
    return publish_views(context, name, packets)


def observe_continued_fraction(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    from number_compiler.api.number_api import AntihydraTermPayload

    compiler = context.compiler
    if context.request.presentation.no_value and options.info == (
        ObservationId.ARITHMETIC_CONTINUED_FRACTION,
    ):
        # This query has an independent decimal source and no term owner.
        ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    else:
        payload = context.term.payload
        if not isinstance(payload, AntihydraTermPayload):
            raise TypeError("continued-fraction observer received a foreign context")
        ledger = payload.term.ledger
    band = options.continued_fraction_band
    temporal_band = options.continued_fraction_temporal_band
    if temporal_band is not None:
        from number_compiler.sequences.antihydra.mahler_cf_temporal_band import (
            temporal_band as build_temporal_band,
        )

        exponent, cut, width, rows = temporal_band
        packet = build_temporal_band(
            exponent,
            cut,
            width,
            rows,
            options.modulus,
            ledger=ledger,
            max_observer_terms=options.max_observer_terms,
            rotor=options.continued_fraction_rotor,
        )
    elif band is None:
        from number_compiler.sequences.antihydra.mahler_continued_fraction_cylinder import (
            continued_fraction_cylinder,
        )

        horizon = options.safety_horizon
        if horizon is None:
            raise ValueError("a CF cylinder requires a physical horizon")
        packet = continued_fraction_cylinder(
            horizon,
            options.continued_fraction_max_coefficients or 20_000,
            ledger=ledger,
            shared_cache=compiler.shared_cache,
        )
    else:
        from number_compiler.sequences.antihydra.mahler_continued_fraction import (
            continued_fraction_band,
        )

        exponent, cut, width, rows = band
        packet = continued_fraction_band(
            exponent,
            cut,
            width,
            rows,
            ledger=ledger,
            shared_cache=compiler.shared_cache,
        )
    context.reserve_observation_storage(ledger, _packet_nodes(packet))
    return publish_observation(
        context, ObservationId.ARITHMETIC_CONTINUED_FRACTION, packet
    )


def _packet_nodes(packet: dict[str, object]) -> int:
    """Charge the bounded continued-fraction payload and its wire projection."""
    pending: list[object] = [packet]
    nodes = 0
    while pending:
        value = pending.pop()
        nodes += 8
        if isinstance(value, int):
            nodes += (2 * value.bit_length() + 63) // 64
        elif isinstance(value, str):
            nodes += len(value)
        elif is_string_object_mapping(value):
            pending.extend(value.values())
        elif is_object_sequence(value):
            pending.extend(value)
    return nodes


def observe_seed_range(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    """The depth belongs to the range operation, independent of the blank run."""
    from number_compiler.sequences.antihydra.mahler_joint_future import (
        MahlerJointFutureAction,
    )
    from number_compiler.sequences.antihydra.mahler_split_window import (
        bounded_word_capacity,
    )

    bits = options.seed_bits
    depth = context.request.index
    if bits is None or not 1 <= bits <= depth:
        raise ValueError("expected a positive seed width within the finite depth")
    split = min(bits, depth // 2)
    limit = options.max_observer_terms
    capacity, setup = bounded_word_capacity(depth, split, limit)
    # A seed consumes its declared width, including leading zeros. The
    # excluded zero is still checked by the range index.
    outputs = min(context.request.presentation.max_output_bits // bits, limit)
    compiler = context.compiler
    ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    owner = ledger.register("mahler-split-range", "observer-scratch")
    # Both word fronts, sorted pairs, index and scratch for the sorted result.
    nodes = (
        128 + capacity * (80 + depth // 4) + min(outputs, 1 << bits) * (10 + bits // 32)
    )
    with ledger.reservation(owner, nodes=nodes):
        index = MahlerJointFutureAction.split_window_index(
            depth, split, max_words=capacity
        )
        if index.setup_branches != setup:
            raise ArithmeticError("finite word count differs from the joint guard")
        seeds = index.seeds(bits, max_candidates=outputs + 1, max_nodes=limit - setup)
        packet: dict[str, object] = {
            "depth": depth,
            "seed_bits": bits,
            "split": split,
            "positive_count": len(seeds),
            "seeds": seeds,
            "setup_branches": setup,
            "range_nodes": index.last_nodes,
            "candidate_tests": index.last_candidates,
            "index_bytes": index.retained_bytes,
            "scope": "positive centered seeds below 2^seed_bits with a nonempty finite fractional guard",
        }
        del index
        context.reserve_observation_storage(ledger, _packet_nodes(packet))
        return publish_observation(context, ObservationId.SAFETY_SEED_RANGE, packet)


def observe_borrow_span(
    context: QueryContext,
    options: AntihydraObservationOptions,
    result: ArithmeticResult,
) -> Packet:
    """Read the ordered binary ports of the corrected scaled product."""
    from dataclasses import asdict

    result.require_source()
    name = ObservationId.ARITHMETIC_BORROW_SPAN
    if result.first_failure_index is not None or result.minimum < 0:
        return publish_observation(
            context,
            name,
            {
                "status": "unknown",
                "first_failure_index": result.first_failure_index,
                "reason": "requested span crosses the ledger barrier",
            },
        )
    span = result.physical_borrow_span(
        (options.borrow_cut,), chunk_width=options.borrow_width, with_carries=True
    )
    raw, correction = span.raw_carries, span.correction_carries
    if raw is None or correction is None:
        raise ArithmeticError("physical span omitted requested carries")
    packet: dict[str, object] = {
        "source_binding": result.source_binding,
        "coordinate": "binary digits of 10^n H_n",
        "carry_bits": options.borrow_width,
        "raw_carry_in": raw.cuts[0].carry,
        "raw_carry_out": raw.cuts[1].carry,
        "correction_carry_in": correction.cuts[0].carry,
        "correction_carry_out": correction.cuts[1].carry,
        **asdict(span.frontier.cuts[0]),
    }
    context.reserve_observation_storage(result.ledger, _packet_nodes(packet))
    return publish_observation(context, name, packet)
