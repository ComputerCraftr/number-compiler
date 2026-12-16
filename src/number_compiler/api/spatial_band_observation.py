"""Read a bounded band from the normal projected term."""

from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import (
    DoubleReverseObservationOptions,
    FiveReverseObservationOptions,
    XorRev8ObservationOptions,
)
from number_compiler.api.observation_adapters import prepare_noop as prepare_noop
from number_compiler.api.observation_adapters import publish_observation
from number_compiler.api.observation_types import ObservationId
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue


_BAND_OPTIONS = (
    DoubleReverseObservationOptions,
    FiveReverseObservationOptions,
    XorRev8ObservationOptions,
)


def admit(context: QueryContext) -> None:
    request = context.request
    options = request.observations
    if ObservationId.SPATIAL_DIGIT_BAND not in options.info:
        return
    if not isinstance(options, _BAND_OPTIONS):
        raise TypeError("expected spatial band observation options")
    end = options.spatial_band_start + options.spatial_band_count - 1
    if end.bit_length() > request.max_index_bits:
        raise BudgetExhausted("digit band coordinate exceeds --max-index-bits")
    bits_per_digit = 3 if isinstance(options, XorRev8ObservationOptions) else 4
    if (
        bits_per_digit * options.spatial_band_count
        > request.presentation.max_output_bits
    ):
        raise BudgetExhausted("digit band exceeds --max-output-bits")


def admit_hermite(context: QueryContext, start: int, count: int) -> None:
    """Admit coordinates and the fixed two-nibble output before acquisition."""
    end = start + count - 1
    if end.bit_length() > context.request.max_index_bits:
        raise BudgetExhausted("Hermite band coordinate exceeds --max-index-bits")
    if context.request.presentation.max_output_bits < 8:
        raise BudgetExhausted("Hermite coefficient pair exceeds --max-output-bits")


def observe(context: QueryContext, name: ObservationId) -> dict[str, JsonValue]:
    options = context.request.observations
    if name is not ObservationId.SPATIAL_DIGIT_BAND or not isinstance(
        options, _BAND_OPTIONS
    ):
        raise ValueError("unsupported digit band observation")
    start, count = options.spatial_band_start, options.spatial_band_count
    term = context.term
    digits = term.read_digit_band(start, count)
    return publish_band(context, name, start, count, term.source_radix, digits)


def publish_band(
    context: QueryContext,
    name: ObservationId,
    start: int,
    count: int,
    radix: int | None,
    digits: Sequence[int],
) -> dict[str, JsonValue]:
    """Publish a previously admitted, units-first band without opening a term."""
    return publish_observation(
        context,
        name,
        {
            "radix": radix,
            "start": start,
            "count": count,
            "order": "units-first",
            "digits": "".join(map(str, digits)),
        },
    )
