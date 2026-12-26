"""Render a source-authenticated finite cutoff without claiming a real value."""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.observation_types import ObservationId, OutputFormat
from number_compiler.api.observation_types import OutputFormat as OutputFormatId
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.arithmetic.fields.certified_real import CertifiedReal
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
    source: Fraction | RootSeed | CertifiedReal
    start: int
    count: int
    max_steps: int
    max_state_bits: int
    max_work: int
    max_tail_digits: int
    presentation: PresentationOptions
    ordinary: bool = False
    spatial_start: int | None = None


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
    value = NumberCompiler(shared_cache=shared_cache).xor_real(
        request.source,
        multiplier,
        max_steps=request.max_steps,
        max_state_bits=request.max_state_bits,
        max_work=request.max_work,
        max_tail_digits=request.max_tail_digits,
    )
    if request.ordinary:
        high = value.high_support()
        if (
            high.integer_component.bit_length() + 3 * len(high.fractional_msd)
            > request.presentation.max_output_bits
        ):
            raise BudgetExhausted("real XOR observation exceeds --max-output-bits")
        print(
            json.dumps(
                {
                    "family": request.family.value,
                    "scope": "two_step_octal_real_digit_oracle",
                    "integer_component": str(high.integer_component),
                    "floor": None
                    if high.floor_value is None
                    else str(high.floor_value),
                    "fractional_octal": "".join(map(str, high.fractional_msd)),
                    "zero_from_exponent": high.zero_from_exponent,
                    "high_support_certified": True,
                },
                sort_keys=True,
            )
        )
        return 0
    band = value.band(request.start, request.count)
    if request.spatial_start is not None:
        from number_compiler.api.observation_types import IndexUnit
        from number_compiler.api.output_schema import query_result

        packet = query_result(
            family=request.family.value,
            index=2,
            index_unit=IndexUnit.ITERATIONS.value,
            output_base=8,
            value=None,
            info={
                ObservationId.SPATIAL_DIGIT_BAND.value: {
                    "digits": list(reversed(band.digits)),
                    "start": request.spatial_start,
                    "coordinate": "radix_relative_left_to_right",
                }
            },
        )
        print(json.dumps(packet, sort_keys=True))
        return 0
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


def normalize_xor_ordinary_seed(args: argparse.Namespace) -> None:
    """Keep exact integer and perfect-root seeds on dynamic-width dispatch."""
    if (
        args.seed is None
        or type(args.seed) is int
        or args.xor_cut_places is not None
        or args.xor_real_band_start is not None
        or args.xor_real_band_count is not None
        or {"spatial_band_start", "spatial_band_count"}
        & set(getattr(args, "_specified", {}))
        or args.info == [ObservationId.SPATIAL_DIGIT_BAND.value]
    ):
        return
    from fractions import Fraction

    from number_compiler.sequences.double_reverse.radix_window import (
        RootSeed,
        estimate_root_work,
        exact_root,
    )

    if isinstance(args.seed, RootSeed):
        require_integer(args.seed.degree, "root degree", 1, 64)
        radicand = args.seed.radicand
        if type(radicand) is not Fraction or radicand < 0:
            raise ValueError("root source must be a nonnegative exact fraction")
        work = estimate_root_work(radicand.numerator.bit_length(), args.seed.degree)
        work += estimate_root_work(radicand.denominator.bit_length(), args.seed.degree)
        if work > args.xor_max_cut_work:
            raise BudgetExhausted("root source exceeds work budget")
        perfect = exact_root(
            radicand, args.seed.degree, args.max_state_bits, label="xor-octal"
        )
        if perfect is not None:
            args.seed = perfect
        if perfect is None or perfect.denominator != 1:
            args.xor_max_cut_work -= work
            if args.xor_max_cut_work < 1:
                raise BudgetExhausted("root source leaves no observation work budget")
    if isinstance(args.seed, Fraction) and args.seed.denominator == 1:
        args.seed = args.seed.numerator


def xor_request_from_args(
    args: argparse.Namespace,
    family: FamilyId,
    parse_index: Callable[[str, int], int],
    parser: argparse.ArgumentParser,
) -> XorFixedMarkerBandRequest | XorIssuedCutRequest | None:
    """Admit only explicitly requested, scoped XOR source observations."""
    specified = set(getattr(args, "_specified", {}))
    spatial = {"spatial_band_start", "spatial_band_count"}
    legacy = {"xor_real_band_start", "xor_real_band_count"}
    canonical = type(args.seed) is not int and (
        bool(specified & spatial)
        or args.info == [ObservationId.SPATIAL_DIGIT_BAND.value]
    )
    legacy_requested = (
        args.xor_real_band_start is not None or args.xor_real_band_count is not None
    )
    if canonical or legacy_requested:
        from fractions import Fraction

        from number_compiler.arithmetic.fields.certified_real import CertifiedReal
        from number_compiler.sequences.double_reverse.radix_window import RootSeed

        allowed = {
            "seed",
            "nth",
            "xor_tail_limit",
            "xor_max_cut_work",
            "format",
            "max_output_bits",
            "max_index_bits",
            "max_fallback_steps",
            "max_state_bits",
        } | (spatial | {"no_value"} if canonical else legacy)
        selected = spatial if canonical else legacy
        if (
            args.nth is None
            or (
                args.info not in ([], [ObservationId.SPATIAL_DIGIT_BAND.value])
                if canonical
                else bool(args.info)
            )
            or not selected <= specified
            or (canonical and legacy_requested)
            or specified - allowed
        ):
            raise ValueError(
                "fixed-marker band needs both bounds and a two-step JSON query"
            )
        if not isinstance(args.seed, Fraction | RootSeed | CertifiedReal):
            raise ValueError("fixed-marker band requires a noninteger exact source")
        limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
        if parse_index(args.nth, limit) != 2:
            raise ValueError("fixed-marker band requires exactly two ticks")
        if canonical:
            from number_compiler.api.spatial_band_observation import admit_bounds

            spatial_start = require_integer(
                args.spatial_band_start, "radix window start"
            )
            count = require_integer(args.spatial_band_count, "digit band count", 1, 128)
            admit_bounds(
                spatial_start,
                count,
                limit,
                max_output_bits=args.max_output_bits,
                bits_per_digit=3,
            )
            start = -(spatial_start + count - 1)
        else:
            spatial_start = None
            start = args.xor_real_band_start
            count = require_integer(
                args.xor_real_band_count, "digit band count", 1, 128
            )
        start = require_integer(start, "octal exponent start", -4096, 4096)
        return XorFixedMarkerBandRequest(
            family,
            args.seed,
            start,
            count,
            args.max_fallback_steps,
            args.max_state_bits,
            args.xor_max_cut_work,
            args.xor_tail_limit,
            PresentationOptions(
                format=OutputFormatId(args.format), max_output_bits=args.max_output_bits
            ),
            spatial_start=spatial_start,
        )
    if args.xor_cut_places is not None:
        from number_compiler.arithmetic.fields.certified_real import CertifiedReal

        if isinstance(args.seed, CertifiedReal):
            raise ValueError("finite XOR cutoff requires an integer, fraction or root")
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
    if args.seed is not None and type(args.seed) is not int:
        from fractions import Fraction

        from number_compiler.arithmetic.fields.certified_real import CertifiedReal
        from number_compiler.sequences.double_reverse.radix_window import RootSeed

        allowed = {
            "seed",
            "nth",
            "xor_tail_limit",
            "xor_max_cut_work",
            "format",
            "max_output_bits",
            "max_index_bits",
            "max_fallback_steps",
            "max_state_bits",
        }
        if (
            not isinstance(args.seed, Fraction | RootSeed | CertifiedReal)
            or args.nth is None
            or args.info
            or set(getattr(args, "_specified", {})) - allowed
        ):
            raise ValueError("octal XOR real query requires an exact two-step source")
        limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
        if parse_index(args.nth, limit) != 2:
            parser.error("octal XOR real query requires exactly two ticks")
        return XorFixedMarkerBandRequest(
            family,
            args.seed,
            0,
            1,
            args.max_fallback_steps,
            args.max_state_bits,
            args.xor_max_cut_work,
            args.xor_tail_limit,
            PresentationOptions(
                format=OutputFormatId(args.format),
                max_output_bits=args.max_output_bits,
            ),
            ordinary=True,
        )
    if {"xor_tail_limit", "xor_max_cut_work", "xor_allow_ambiguous"} & set(
        getattr(args, "_specified", {})
    ):
        raise ValueError("XOR source limits require an explicit source observation")
    return None
