"""Publish an ordered jet only from a checked five-reversal spatial source."""

from typing import TYPE_CHECKING

from number_compiler.api.cli_types import FiveReverseObservationOptions
from number_compiler.api.observation_adapters import publish_observation
from number_compiler.api.observation_types import ObservationId, OutputStatus
from number_compiler.api.reverse_payloads import FiveReverseTermPayload

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue


def observe(context: "QueryContext") -> dict[str, "JsonValue"]:
    options = context.request.observations
    payload = context.term.payload
    if not isinstance(options, FiveReverseObservationOptions) or not isinstance(
        payload, FiveReverseTermPayload
    ):
        raise TypeError("five-reversal Hermite requires its source-owned term")
    result = payload.term.read_spatial_hermite(
        options.spatial_band_start, options.spatial_band_count
    )
    if result is None:
        return publish_observation(
            context,
            ObservationId.SPATIAL_HERMITE,
            {
                "status": OutputStatus.UNAVAILABLE.value,
                "reason": "requested band has no admitted ordered spatial source",
            },
        )
    return publish_observation(
        context,
        ObservationId.SPATIAL_HERMITE,
        {
            "radix": 10,
            "start": options.spatial_band_start,
            "count": options.spatial_band_count,
            "order": "units-first",
            "coordinate": "z=y-1",
            "modulus": 16,
            "coefficients": result,
        },
    )
