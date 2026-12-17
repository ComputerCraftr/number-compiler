"""Command presentation for exact radix-marked 2rev10 values."""

from __future__ import annotations

import json
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.observation_types import OutputFormat

if TYPE_CHECKING:
    from fractions import Fraction


@dataclass(frozen=True, slots=True)
class RationalDoubleReverseRequest:
    seed: Fraction
    ticks: int
    presentation: PresentationOptions
    max_steps: int
    max_state_bits: int


def execute_rational_double_reverse(
    request: RationalDoubleReverseRequest, *, shared_cache: bool
) -> int:
    from number_compiler.api.cli_render import radix_string
    from number_compiler.api.json_output import json_integers
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.observation_types import IndexUnit
    from number_compiler.api.output_schema import query_result
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    presentation = request.presentation
    if presentation.format is OutputFormat.SYMBOLIC:
        raise ValueError("noninteger 2rev10 supports value or JSON output")
    value = NumberCompiler(
        max_cached_terms=0, shared_cache=shared_cache
    ).nth_rational_double_reverse(
        request.seed,
        request.ticks,
        max_steps=request.max_steps,
        max_state_bits=request.max_state_bits,
    )
    bits = value.numerator.bit_length()
    if value.denominator != 1:
        bits += value.denominator.bit_length()
    if bits > presentation.max_output_bits:
        raise BudgetExhausted("rational 2rev10 value exceeds --max-output-bits")
    rendered = radix_string(value.numerator, presentation.output_base)
    if value.denominator != 1:
        rendered += "/" + radix_string(value.denominator, presentation.output_base)
    if presentation.format is OutputFormat.JSON:
        packet = query_result(
            family="2rev10",
            index=request.ticks,
            index_unit=IndexUnit.ITERATIONS.value,
            output_base=presentation.output_base,
            value=rendered,
            info={},
        )
        print(json.dumps(json_integers(packet), sort_keys=True))
    else:
        print(rendered)
    return 0
