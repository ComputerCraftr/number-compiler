"""Read a bounded octal band from the normal projected term."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.api.cli_types import XorRev8ObservationOptions
from number_compiler.api.observation_adapters import prepare_noop as prepare_noop
from number_compiler.api.observation_adapters import publish_observation
from number_compiler.api.observation_types import ObservationId

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue


def admit(context: QueryContext) -> None:
    request = context.request
    options = request.observations
    if not isinstance(options, XorRev8ObservationOptions):
        raise TypeError("expected XOR reversal observation options")
    if ObservationId.SPATIAL_DIGIT_BAND not in options.info:
        return
    end = options.spatial_band_start + options.spatial_band_count - 1
    if end.bit_length() > request.max_index_bits:
        raise ValueError("octal band coordinate exceeds --max-index-bits")
    if 3 * options.spatial_band_count > request.presentation.max_output_bits:
        raise ValueError("octal band exceeds --max-output-bits")


def observe(context: QueryContext, name: ObservationId) -> dict[str, JsonValue]:
    options = context.request.observations
    if name is not ObservationId.SPATIAL_DIGIT_BAND or not isinstance(
        options, XorRev8ObservationOptions
    ):
        raise ValueError("unsupported XOR reversal observation")
    start, count = options.spatial_band_start, options.spatial_band_count
    digits = context.term.read_digit_band(start, count)
    return publish_observation(
        context,
        name,
        {
            "radix": 8,
            "start": start,
            "count": count,
            "order": "units-first",
            "digits": "".join(map(str, digits)),
        },
    )
