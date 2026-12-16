"""Explicit prime carry observations on a bounded consecutive source."""

from __future__ import annotations

from contextlib import closing
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import PrimeObservationOptions
from number_compiler.api.observation_adapters import (
    observation_options,
    publish_observation,
)
from number_compiler.api.observation_adapters import (
    prepare_noop as prepare_noop,
)
from number_compiler.api.observation_types import ObservationId
from number_compiler.api.output_schema import JsonValue
from number_compiler.api.query_types import PrimeTermQuery

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext


def admit_prime(context: QueryContext) -> None:
    if ObservationId.ARITHMETIC_HEX_CARRY not in context.request.observations.info:
        return
    from number_compiler.sequences.prime.ordered_hex_carry import MAX_ROWS, START_PRIME

    query = context.request.execution
    if (
        type(query) is not PrimeTermQuery
        or query.start != START_PRIME
        or query.index >= MAX_ROWS
    ):
        raise ValueError(
            f"arithmetic.hex-carry requires --start {START_PRIME} and --nth below {MAX_ROWS}"
        )


def observe_prime(context: QueryContext, name: ObservationId) -> dict[str, JsonValue]:
    from number_compiler.sequences.prime.ordered_hex_carry import PrimeHexCarry

    query = context.request.execution
    if (
        name is not ObservationId.ARITHMETIC_HEX_CARRY
        or type(query) is not PrimeTermQuery
    ):
        raise ValueError("unsupported prime observation")
    admit_prime(context)
    mode = observation_options(context, PrimeObservationOptions).prime_hex_carry_mode
    with closing(
        PrimeHexCarry(
            max_states=query.max_prime_states,
            max_work=query.max_prime_work,
            max_stages=query.max_prime_stages,
            paired=None if mode == "auto" else mode != "literal",
            native_histogram=mode in ("paired-native", "paired-window"),
            native_window=mode == "paired-window",
        )
    ) as source:
        packet = source.read(query.index).packet()
        if mode == "auto":
            if source.native_window_steps:
                packet["mode"] = "paired-window"
            elif source.native_histogram_steps:
                packet["mode"] = "paired-native"
            else:
                packet["mode"] = "paired" if source.histogram_only_steps else "literal"
        else:
            packet["mode"] = mode
        packet["rows_computed"] = source.rows_computed
        if source.histogram_only_steps:
            packet["histogram_only_steps"] = source.histogram_only_steps
        if source.native_histogram_steps:
            packet["native_histogram_steps"] = source.native_histogram_steps
        if source.native_factor_segments:
            packet["native_factor_segments"] = source.native_factor_segments
        if source.native_window_batches:
            packet["native_window_batches"] = source.native_window_batches
            packet["native_window_steps"] = source.native_window_steps
        packet["source_input_digits"] = source.input_digits
        packet["source_paired_carry_updates"] = source.carry_updates
        packet["source_rejected_lift_digits"] = source.rejected_lift_digits
        packet["source_matrix_fragments"] = source.matrix_fragments
        return publish_observation(context, name, packet)
