"""Source-owned spatial octal bands and signed ordered Hermite readouts."""

from typing import TYPE_CHECKING

from number_compiler.api.cli_types import XorRev8ObservationOptions
from number_compiler.api.observation_adapters import prepare_noop as prepare_noop
from number_compiler.api.observation_adapters import publish_observation
from number_compiler.api.observation_types import ObservationId
from number_compiler.api.reverse_payloads import XorRev8TermPayload
from number_compiler.api.spatial_band_observation import admit as admit_band
from number_compiler.api.spatial_band_observation import observe as observe_band

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue


def admit(context: "QueryContext") -> None:
    admit_band(context)
    options = context.request.observations
    if ObservationId.SPATIAL_HERMITE not in options.info:
        return
    if not isinstance(options, XorRev8ObservationOptions):
        raise TypeError("expected octal Hermite observation options")
    end = options.spatial_band_start + options.spatial_band_count - 1
    if end.bit_length() > context.request.max_index_bits:
        raise ValueError("Hermite band coordinate exceeds --max-index-bits")
    if context.request.presentation.max_output_bits < 8:
        raise ValueError("Hermite coefficient pair exceeds --max-output-bits")


def observe(context: "QueryContext", name: ObservationId) -> dict[str, "JsonValue"]:
    if name is ObservationId.SPATIAL_DIGIT_BAND:
        return observe_band(context, name)
    options = context.request.observations
    if name is not ObservationId.SPATIAL_HERMITE or not isinstance(
        options, XorRev8ObservationOptions
    ):
        raise ValueError("unsupported octal spatial observation")
    payload = context.term.payload
    if not isinstance(payload, XorRev8TermPayload):
        raise TypeError("octal Hermite requires its source-owned term")
    result = payload.term.read_hermite_band(
        options.spatial_band_start, options.spatial_band_count
    )
    return publish_observation(
        context,
        name,
        {
            "radix": 8,
            "start": options.spatial_band_start,
            "count": options.spatial_band_count,
            "order": "units-first",
            "coordinate": "z=y-1",
            "modulus": 16,
            "coefficients": result,
        },
    )
