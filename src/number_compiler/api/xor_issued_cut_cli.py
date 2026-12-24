"""Render a source-authenticated finite cutoff without claiming a real value."""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.observation_types import OutputFormat
from number_compiler.api.observation_types import OutputFormat as OutputFormatId
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.sequences.double_reverse.radix_window import RootSeed


def xor_source_multiplier(family: FamilyId) -> int:
    """Reject foreign families at the scoped source-observation boundary."""
    if family is FamilyId.XOR2REV8:
        return 2
    if family is FamilyId.XOR3REV8:
        return 3
    raise ValueError("XOR source observation requires an octal XOR family")


@dataclass(frozen=True, slots=True)
class XorIssuedCutRequest:
    family: FamilyId
    source: int | Fraction | RootSeed
    places: int
    max_steps: int
    max_state_bits: int
    max_work: int
    allow_ambiguous: bool
    presentation: PresentationOptions


def execute_xor_issued_cut(request: XorIssuedCutRequest, *, shared_cache: bool) -> int:
    """Render only the checked finite cutoff and its source-side carry facts."""
    from number_compiler.api.number_api import NumberCompiler

    if request.presentation.format is not OutputFormat.JSON:
        raise ValueError("issued XOR cutoff requires JSON output")
    multiplier = xor_source_multiplier(request.family)
    cut = NumberCompiler(shared_cache=shared_cache).issue_xor_source_cut(
        request.source,
        request.places,
        multiplier,
        max_steps=request.max_steps,
        max_state_bits=request.max_state_bits,
        max_work=request.max_work,
        allow_ambiguous=request.allow_ambiguous,
    )
    if (
        sum(
            (
                cut.source_integer.bit_length(),
                cut.first_integer.bit_length(),
                cut.second_integer.bit_length(),
                cut.finite_scaled_value.numerator.bit_length(),
                cut.finite_scaled_value.denominator.bit_length(),
                *(value.bit_length() for value in cut.reflected_integers),
                *(value.bit_length() for value in cut.products),
            )
        )
        > request.presentation.max_output_bits
    ):
        raise BudgetExhausted("issued XOR cutoff exceeds --max-output-bits")
    print(
        json.dumps(
            {
                "family": request.family.value,
                "scope": "source_authenticated_finite_cut_only",
                "source_kind": cut.source_kind,
                "places": cut.places,
                "source_integer": str(cut.source_integer),
                "first_integer": str(cut.first_integer),
                "second_integer": str(cut.second_integer),
                "widths": list(cut.widths),
                "reflected_integers": [str(value) for value in cut.reflected_integers],
                "products_before_xor": [str(value) for value in cut.products],
                "forward_carry": cut.forward_carry,
                "alternate_carry": cut.alternate_carry,
                "finite_scaled_value": str(cut.finite_scaled_value),
                "reflected_infinite_sheet_authenticated": False,
            },
            sort_keys=True,
        )
    )
    return 0


@dataclass(frozen=True, slots=True)
class XorFixedMarkerBandRequest:
    family: FamilyId
    source: Fraction | RootSeed
    start: int
    count: int
    max_steps: int
    max_state_bits: int
    max_work: int
    max_tail_digits: int
    presentation: PresentationOptions


def execute_xor_fixed_marker_band(
    request: XorFixedMarkerBandRequest, *, shared_cache: bool
) -> int:
    """Return only the authenticated fixed-marker band, not a scalar."""
    from number_compiler.api.number_api import NumberCompiler

    if request.presentation.format is not OutputFormat.JSON:
        raise ValueError("fixed-marker XOR band requires JSON output")
    if request.count * 3 > request.presentation.max_output_bits:
        raise BudgetExhausted("fixed-marker band exceeds --max-output-bits")
    multiplier = xor_source_multiplier(request.family)
    band = NumberCompiler(shared_cache=shared_cache).xor_fixed_marker_band(
        request.source,
        multiplier,
        request.start,
        request.count,
        max_steps=request.max_steps,
        max_state_bits=request.max_state_bits,
        max_work=request.max_work,
        max_tail_digits=request.max_tail_digits,
    )
    print(
        json.dumps(
            {
                "family": request.family.value,
                "scope": "fixed_marker_two_step_digit_band",
                "integer_width": band.integer_width,
                "start_exponent": band.start,
                "digits": list(band.digits),
                "carry_refinement_digits": band.carry_refinement_digits,
                "full_real_scalar_proved": False,
                "finite_high_support_proved": False,
            },
            sort_keys=True,
        )
    )
    return 0


def xor_request_from_args(
    args: argparse.Namespace, family: FamilyId, parse_index: Callable[[str, int], int]
) -> XorFixedMarkerBandRequest | XorIssuedCutRequest | None:
    """Admit only explicitly requested, scoped XOR source observations."""
    if args.xor_real_band_start is not None or args.xor_real_band_count is not None:
        from fractions import Fraction

        from number_compiler.sequences.double_reverse.radix_window import (
            RootSeed,
        )

        allowed = {
            "seed",
            "nth",
            "xor_real_band_start",
            "xor_real_band_count",
            "xor_tail_limit",
            "xor_max_cut_work",
            "format",
            "max_output_bits",
            "max_index_bits",
            "max_fallback_steps",
            "max_state_bits",
        }
        if (
            args.nth is None
            or args.info
            or args.xor_real_band_start is None
            or args.xor_real_band_count is None
            or set(getattr(args, "_specified", {})) - allowed
        ):
            raise ValueError(
                "fixed-marker band needs both bounds and a two-step JSON query"
            )
        if not isinstance(args.seed, (Fraction, RootSeed)):
            raise ValueError("fixed-marker band requires a noninteger exact source")
        limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
        if parse_index(args.nth, limit) != 2:
            raise ValueError("fixed-marker band requires exactly two ticks")
        return XorFixedMarkerBandRequest(
            family,
            args.seed,
            require_integer(
                args.xor_real_band_start, "octal exponent start", -4096, 4096
            ),
            require_integer(args.xor_real_band_count, "digit band count", 1, 128),
            args.max_fallback_steps,
            args.max_state_bits,
            args.xor_max_cut_work,
            args.xor_tail_limit,
            PresentationOptions(
                format=OutputFormatId(args.format),
                max_output_bits=args.max_output_bits,
            ),
        )
    if args.xor_cut_places is not None:
        allowed = {
            "seed",
            "nth",
            "xor_cut_places",
            "xor_allow_ambiguous",
            "xor_max_cut_work",
            "format",
            "max_output_bits",
            "max_index_bits",
            "max_fallback_steps",
            "max_state_bits",
        }
        if (
            args.nth is None
            or args.info
            or set(getattr(args, "_specified", {})) - allowed
        ):
            raise ValueError("issued XOR cutoff needs a two-step JSON query")
        limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
        if parse_index(args.nth, limit) != 2:
            raise ValueError("issued XOR cutoff requires exactly two ticks")
        return XorIssuedCutRequest(
            family,
            args.seed,
            require_integer(args.xor_cut_places, "octal fractional places", 0, 4096),
            args.max_fallback_steps,
            args.max_state_bits,
            args.xor_max_cut_work,
            args.xor_allow_ambiguous,
            PresentationOptions(
                format=OutputFormatId(args.format),
                max_output_bits=args.max_output_bits,
            ),
        )
    if {"xor_tail_limit", "xor_max_cut_work", "xor_allow_ambiguous"} & set(
        getattr(args, "_specified", {})
    ):
        raise ValueError("XOR source limits require an explicit source observation")
    if args.seed is not None and type(args.seed) is not int:
        raise ValueError("noninteger XOR requires an explicit source observation")
    return None
