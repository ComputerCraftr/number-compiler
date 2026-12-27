"""Typed finite CF observation for the proved padded sqrt(8) source."""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.json_output import json_integers
from number_compiler.api.observation_types import IndexUnit, ObservationId, OutputFormat
from number_compiler.api.output_schema import JsonValue, query_result
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class Y1CFRequest:
    source_digits: int
    coefficients: int
    max_source_digits: int
    max_coefficients: int
    max_state_bits: int
    presentation: PresentationOptions

    def __post_init__(self) -> None:
        require_integer(self.source_digits, "continued_fraction_source_digits", 0)
        require_integer(self.coefficients, "continued_fraction_coefficients", 0)
        require_integer(
            self.max_source_digits, "continued_fraction_max_source_digits", 0
        )
        require_integer(self.max_coefficients, "continued_fraction_max_coefficients", 1)
        require_integer(self.max_state_bits, "max_state_bits", 1)
        if type(self.presentation) is not PresentationOptions:
            raise TypeError("presentation must be PresentationOptions")
        if (
            self.source_digits > self.max_source_digits
            or self.coefficients > self.max_coefficients
        ):
            raise BudgetExhausted("Y1 CF requested work exceeds its budget")
        if self.coefficients and 8 * self.source_digits + 7 > self.max_state_bits:
            raise BudgetExhausted("Y1 CF source exceeds --max-state-bits")
        if self.coefficients > self.presentation.max_output_bits:
            raise BudgetExhausted("Y1 CF coefficient demand exceeds --max-output-bits")
        if (
            self.presentation.output_base != 10
            or self.presentation.format is OutputFormat.SYMBOLIC
        ):
            raise ValueError("Y1 CF supports value or JSON output")


def y1_cf_request(
    args: argparse.Namespace, bounded_index: Callable[[str, int], int]
) -> Y1CFRequest:
    """Reject other sources, coordinates, mixed observations and unfunded work."""
    selected = ObservationId.ARITHMETIC_CONTINUED_FRACTION
    specified = set(getattr(args, "_specified", {}))
    allowed = {
        "seed",
        "nth",
        "info",
        "format",
        "no_value",
        "max_steps",
        "max_state_bits",
        "max_output_bits",
        "max_index_bits",
        "continued_fraction_source_digits",
        "continued_fraction_coefficients",
        "continued_fraction_max_source_digits",
        "continued_fraction_max_coefficients",
    }
    if specified - allowed or args.info != [selected.value]:
        raise ValueError(
            "Y1 CF requires its single observation without trace or mixed options"
        )
    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    if (
        not isinstance(args.seed, RootSeed)
        or args.seed.degree != 2
        or args.seed.radicand != Fraction(8)
    ):
        raise ValueError("Y1 CF requires the exact sqrt(8) source")
    if (
        args.nth is None
        or bounded_index(
            args.nth, require_integer(args.max_index_bits, "max_index_bits", 1)
        )
        != 2
    ):
        raise ValueError("Y1 CF requires exactly two physical ticks")
    if require_integer(args.max_steps, "max_steps", 0) < 2:
        raise BudgetExhausted("Y1 CF physical tick budget exceeded")
    return Y1CFRequest(
        args.continued_fraction_source_digits,
        args.continued_fraction_coefficients,
        args.continued_fraction_max_source_digits,
        4096
        if args.continued_fraction_max_coefficients is None
        else args.continued_fraction_max_coefficients,
        args.max_state_bits,
        PresentationOptions(
            format=OutputFormat(args.format),
            max_output_bits=args.max_output_bits,
            no_value=args.no_value,
        ),
    )


def execute_y1_cf(request: Y1CFRequest) -> int:
    from number_compiler.arithmetic.fields.certified_cf_interval import CFReadoutBudget
    from number_compiler.sequences.double_reverse.y1_continued_fraction import (
        y1_continued_fraction,
    )

    budget = CFReadoutBudget(request.max_source_digits, request.max_coefficients)
    result = y1_continued_fraction(
        request.source_digits, request.coefficients, budget=budget
    )
    if (
        sum(max(1, abs(value).bit_length()) for value in result.coefficients)
        > request.presentation.max_output_bits
    ):
        raise BudgetExhausted("Y1 CF coefficients exceed --max-output-bits")
    info: dict[str, dict[str, JsonValue]] = {
        ObservationId.ARITHMETIC_CONTINUED_FRACTION.value: {
            "coefficients": list(result.coefficients),
            "complete": result.complete,
            "source_digits": budget.source_digits,
            "requested_coefficients": budget.coefficients,
            "source": "sqrt(8)",
            "ticks": 2,
        }
    }
    packet = query_result(
        family="2rev10",
        index=2,
        index_unit=IndexUnit.ITERATIONS.value,
        output_base=10,
        value=None,
        info=info,
    )
    rendered = json.dumps(json_integers(packet), sort_keys=True)
    if request.presentation.format is OutputFormat.JSON:
        print(rendered)
    else:
        print(rendered, file=sys.stderr)
    return 0 if result.complete else 3
