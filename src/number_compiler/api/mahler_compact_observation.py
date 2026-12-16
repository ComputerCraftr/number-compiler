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
from number_compiler.resources.budget_exhausted import BudgetExhausted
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
    polynomial = options.continued_fraction_polynomial
    form = options.continued_fraction_covector
    exact = options.continued_fraction_exact_count
    selected = exact if exact is not None else options.continued_fraction_defect
    packet: dict[str, object]
    if options.continued_fraction_face_sums is not None:
        from number_compiler.sequences.antihydra.mahler_cf_faces import pow5_faces

        seed, k, s, target = options.continued_fraction_face_sums
        if (
            17 * 7 * (25 if target == 25 else 1)
            > context.request.presentation.max_output_bits
        ):
            raise BudgetExhausted("pow5 face sums exceed --max-output-bits")
        owner = ledger.register("cf-face-sums", "observer-scratch")
        capacity = 1 << 20
        if ledger.max_nodes is not None:
            capacity = min(capacity, ledger.max_nodes - ledger.nodes)
        with ledger.reservation(owner, nodes=capacity):
            moments = pow5_faces(
                k,
                s,
                seed,
                -1 if target == 25 else target,
                max_work=options.max_observer_terms,
                max_bytes=8 * capacity,
            )
        packet = {
            "authority_scope": "pow5-top-port-hasse",
            "exponent": seed,
            "suffix_width": k,
            "stride_log2": s - 2,
            "period": 1 << (k - s),
            "modulus": options.modulus,
            "face": "all" if target == 25 else target,
            "orders": tuple(range(7)),
            **moments,
        }
    elif selected is not None:
        from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
        from number_compiler.resources.ledger import LedgerReservation
        from number_compiler.sequences.antihydra.mahler_cf_lucas_carry import (
            settled_lucas_defect,
        )

        n, depth, span, left, right, free, fixed, sector = selected
        if (
            exact is not None
            and free.bit_count() + 1 > context.request.presentation.max_output_bits
        ):
            raise BudgetExhausted("projective count exceeds --max-output-bits")
        owner = ledger.register("cf-projective-face", "observer-scratch")
        with LedgerReservation(ledger, owner) as scratch:
            result = settled_lucas_defect(
                n,
                depth,
                span,
                (left, right),
                MaskedFace(free, fixed),
                scratch,
                sector=sector,
                exact_counts=exact is not None,
                max_work=options.max_observer_terms,
            )
        packet = {
            "authority_scope": "settled-projective-defect",
            "exponent": n,
            "cut": depth,
            "width": span,
            "rows": (left, right),
            "free_mask": free,
            "fixed_mask": fixed,
            "sector": sector,
            "parity": result.parity_mask,
            "work": {
                "coefficient_work": result.work,
                "peak_modes": result.peak_modes,
                "prefix_bits": result.prefix_bits,
                "stages": result.stages,
                "rank_intervals": result.rank_intervals,
                "native": result.native,
                "separator_joins": result.separator_joins,
                "separator_lanes": result.separator_lanes,
            },
        }
        if exact is not None:
            if result.defect_counts is None:
                raise ArithmeticError("missing exact projective count")
            packet["count"] = result.defect_counts[0]
    elif polynomial is not None:
        from number_compiler.sequences.antihydra.mahler_cf_exclusion import (
            exclude_cf_polynomial,
        )

        witness = exclude_cf_polynomial(
            polynomial,
            ledger=ledger,
            shared_cache=compiler.shared_cache,
            max_coefficients=options.continued_fraction_max_coefficients or 4096,
        )
        packet = {
            "source_law": "decimal-powers-of-five",
            "authority_scope": "complete-cf-polynomial-exclusion",
            "status": "available" if witness.excluded else "unavailable",
            "decision": "excluded" if witness.excluded else "unresolved",
            "reason": witness.reason,
            "polynomial": polynomial,
            "first_prefix": witness.first_prefix,
            "previous_roots": witness.previous_roots,
            "remaining_roots": witness.remaining_roots,
            "work": {"blocks": witness.source_blocks, "root_probes": witness.probes},
        }
    elif options.continued_fraction_complete_rows is not None and form is None:
        from number_compiler.sequences.antihydra.mahler_cf_complete_product import (
            complete_ordered_product,
        )

        packet = complete_ordered_product(
            options.continued_fraction_complete_rows,
            options.modulus,
            ledger=ledger,
            max_observer_terms=options.max_observer_terms,
        )
    elif form is not None:
        from number_compiler.sequences.antihydra.mahler_cf_covector import (
            complete_character,
            settled_covector,
        )

        complete = options.continued_fraction_complete_rows
        if complete is not None:
            projection = complete_character(
                1, complete, form, options.modulus, ledger=ledger
            )
            packet = {
                "authority_scope": "complete-row-covector",
                "exponent": 1,
                "rows": complete,
            }
        else:
            if temporal_band is None:
                raise ValueError("a CF covector requires source coordinates")
            exponent, cut, width, rows = temporal_band
            projection = settled_covector(
                exponent,
                cut,
                width,
                rows,
                form,
                options.modulus,
                ledger=ledger,
                max_observer_terms=options.max_observer_terms,
            )
            packet = {
                "authority_scope": "fixed-width-temporal-covector",
                "exponent": exponent,
                "cut": cut,
                "width": width,
                "rows": rows,
                "cycle_rows": projection.cycle_rows,
                "cycle_order": projection.cycle_order,
                "matrix_modulus": projection.matrix_modulus,
            }
        packet.update(
            {
                "source_law": "decimal-powers-of-five",
                "status": "available",
                "modulus": options.modulus,
                "form": form,
                "coefficients": projection.coefficients,
                "route": projection.route,
                "work": {
                    "rows": projection.opened_rows,
                    "digits": projection.opened_digits,
                    "differences": projection.differences,
                },
            }
        )
    elif temporal_band is not None:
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


def observe_seed_count(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    """Count without constructing or sorting the seed list."""
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.antihydra.mahler_quarter_count import (
        count_quarter_seeds,
        quarter_plan,
    )
    from number_compiler.sequences.antihydra.mahler_suffix_window import (
        sparse_nodes,
        suffix_range,
    )

    bits = options.seed_bits
    if bits is None:
        raise ValueError("finite range needs --seed-bits")
    compiler = context.compiler
    ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    depth = context.request.index
    limit = options.max_observer_terms
    if not 1 <= bits <= depth <= 4096 or not 1 <= limit <= 1_000_000:
        raise ValueError("invalid finite seed range or work budget")
    try:
        quarter_plan(bits, depth, limit)
    except BlockContextBudgetExceeded:
        nodes = sparse_nodes(bits, depth, limit)
        owner = ledger.register("mahler-sparse-count", "observer-scratch")
        with ledger.reservation(owner, nodes=nodes):
            result = suffix_range(bits, depth, limit=limit, outputs=0, count_only=True)
            values = {
                "positive_count": result.positive_count,
                "setup_branches": result.setup_branches,
                "charged_units": result.setup_branches + result.last_nodes,
                "window_tests": result.last_nodes,
                "candidate_tests": result.last_candidates,
                "workspace_nodes": nodes,
                "index_bytes": result.retained_bytes,
            }
    else:
        values = count_quarter_seeds(bits, depth, max_work=limit, ledger=ledger)
    packet: dict[str, object] = {"depth": depth, "seed_bits": bits, **values}
    context.reserve_observation_storage(ledger, _packet_nodes(packet))
    return publish_observation(context, ObservationId.SAFETY_SEED_COUNT, packet)


def observe_seed_range(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    """The depth belongs to the range operation, independent of the blank run."""
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.antihydra.mahler_joint_future import (
        MahlerJointFutureAction,
    )
    from number_compiler.sequences.antihydra.mahler_split_window import (
        bounded_word_capacity,
    )
    from number_compiler.sequences.antihydra.mahler_suffix_window import (
        sparse_nodes,
        suffix_range,
    )

    bits = options.seed_bits
    depth = context.request.index
    if bits is None or not 1 <= bits <= depth:
        raise ValueError("expected a positive seed width within the finite depth")
    split = min(bits, depth // 2)
    limit = options.max_observer_terms
    capacity = setup = 0
    try:
        capacity, setup = bounded_word_capacity(depth, split, limit)
    except BlockContextBudgetExceeded:
        # No words have been acquired.
        sparse = sparse_nodes(bits, depth, limit)
    else:
        # A balanced bank pays one probe per left word plus every scanned
        # pair. Use mean occupancy only to select an algorithm. Both joins
        # still enforce the exact budget as they run.
        sparse = 0
        if (
            2 * split == depth
            and 10 <= depth - bits <= split
            and setup + capacity + (capacity**2 >> (depth - bits)) > limit
        ):
            try:
                sparse = sparse_nodes(bits, depth, limit)
            except BlockContextBudgetExceeded:
                pass  # The existing split still has a valid setup plan.
    # A seed consumes its declared width, including leading zeros. The
    # excluded zero is still checked by the range index.
    outputs = min(context.request.presentation.max_output_bits // bits, limit)
    compiler = context.compiler
    ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    owner = ledger.register("mahler-split-range", "observer-scratch")
    # Both word fronts, sorted pairs, index and scratch for the sorted result.
    nodes = (sparse or 128 + capacity * (80 + depth // 4)) + min(outputs, 1 << bits) * (
        10 + bits // 32
    )
    with ledger.reservation(owner, nodes=nodes):
        if sparse:
            result = suffix_range(bits, depth, limit=limit, outputs=outputs)
            split, setup, seeds = result.split, result.setup_branches, result.seeds
            visits, tests, size = (
                result.last_nodes,
                result.last_candidates,
                result.retained_bytes,
            )
        else:
            index = MahlerJointFutureAction.split_window_index(
                depth, split, max_words=capacity
            )
            if index.setup_branches != setup:
                raise ArithmeticError("finite word count differs from the joint guard")
            seeds = index.seeds(
                bits, max_candidates=outputs + 1, max_nodes=limit - setup
            )
            visits, tests, size = (
                index.last_nodes,
                index.last_candidates,
                index.retained_bytes,
            )
            del index
        packet: dict[str, object] = {
            "depth": depth,
            "seed_bits": bits,
            "split": split,
            "positive_count": len(seeds),
            "seeds": seeds,
            "setup_branches": setup,
            "range_nodes": visits,
            "candidate_tests": tests,
            "index_bytes": size,
            "scope": "positive centered seeds below 2^seed_bits with a nonempty finite fractional guard",
        }
        context.reserve_observation_storage(ledger, _packet_nodes(packet))
        return publish_observation(context, ObservationId.SAFETY_SEED_RANGE, packet)


def observe_raw_suffix(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    from dataclasses import asdict

    from number_compiler.sequences.antihydra.mahler_raw_suffix import raw_suffix_action

    compiler = context.compiler
    ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    action = raw_suffix_action(
        context.request.index,
        options.suffix_width,
        options.suffix_split,
        ledger=ledger,
        max_work=options.max_observer_terms,
    )
    packet: dict[str, object] = {
        "source": "15^nth",
        "width": options.suffix_width,
        "split": options.suffix_split,
        **asdict(action),
    }
    context.reserve_observation_storage(ledger, _packet_nodes(packet))
    return publish_observation(context, ObservationId.ARITHMETIC_RAW_SUFFIX, packet)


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


def observe_seed_exclusion(
    context: QueryContext, options: AntihydraObservationOptions
) -> Packet:
    from number_compiler.sequences.antihydra.mahler_exclusion import finite_exclusion

    bits = options.seed_bits
    if bits is None:
        raise ValueError("finite exclusion needs --seed-bits")
    compiler = context.compiler
    ledger = ResourceLedger(compiler.max_context_nodes, compiler.max_cache_entries)
    depth = context.request.index
    result = finite_exclusion(
        bits,
        depth,
        options.exit_limit,
        max_work=options.max_observer_terms,
        ledger=ledger,
    )
    unresolved = result["unresolved"]
    survivors = result["positive_count"]
    total = (1 << bits) - 1
    packet: dict[str, object] = {
        "depth": depth,
        "seed_bits": bits,
        "exit_limit": options.exit_limit,
        "status": "unknown" if unresolved else "available",
        "completion": "incomplete" if unresolved else "complete",
        "total_positive_seeds": total,
        "initial_depth_survivors": survivors,
        "excluded_through_horizon": total - unresolved,
        "undecided": unresolved,
        "continuation_horizon": options.exit_limit,
        "all_excluded": unresolved == 0,
        **result,
    }
    if result["last_exit"]:
        packet["last_observed_exit"] = result["last_exit"]
        if not unresolved:
            packet["certified_worst_case_exit"] = result["last_exit"]
    if unresolved:
        del packet["last_exit"]
    if not result["last_exit"]:
        for field in ("first_exit", "last_exit", "last_seed"):
            packet.pop(field, None)
    context.reserve_observation_storage(ledger, _packet_nodes(packet))
    return publish_observation(context, ObservationId.SAFETY_SEED_EXCLUSION, packet)
