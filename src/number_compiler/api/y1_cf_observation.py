"""Typed finite CF observation for the proved padded sqrt(8) source."""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import TYPE_CHECKING, Literal

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.json_output import json_integers
from number_compiler.api.observation_types import IndexUnit, ObservationId, OutputFormat
from number_compiler.api.output_schema import JsonValue, query_result
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.backward_radix import (
        PairedRationalCFSource,
        PairedRationalSecondCut,
    )
    from number_compiler.arithmetic.fields.certified_cf_interval import (
        CFReadoutBudget,
        GuardedCFInterval,
    )
    from number_compiler.arithmetic.fields.certified_real import CertifiedReal
    from number_compiler.sequences.double_reverse.radix_window import RootSeed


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


@dataclass(frozen=True, slots=True)
class RationalCutCFRequest:
    """An explicitly marked finite source cut, distinct from the canonical term."""

    source: Fraction | RootSeed | CertifiedReal
    cut: int
    source_digits: int
    coefficients: int
    max_source_digits: int
    max_coefficients: int
    max_state_bits: int
    max_work: int
    presentation: PresentationOptions
    family: FamilyId = FamilyId.DOUBLE_REVERSE
    radix: int | None = None
    multiplier: int | None = None
    mode: Literal["finite", "marked", "phase"] | None = None
    ticks: int = 2

    def __post_init__(self) -> None:
        from number_compiler.sequences.double_reverse.radix_window import RootSeed

        require_integer(self.ticks, "physical ticks", 1)
        if self.mode not in ("finite", "marked") and self.ticks != 2:
            raise ValueError("phase observation requires two physical ticks")
        if self.mode not in (None, "phase", "finite", "marked"):
            raise ValueError("unknown physical cut mode")
        if self.mode == "marked" and isinstance(self.source, Fraction):
            raise ValueError("marked cut mode requires a certified real source")
        if self.mode in ("finite", "phase") and type(self.source) is not Fraction:
            raise ValueError(f"{self.mode} cut mode requires a rational source")
        widths: tuple[int, ...]
        if isinstance(self.source, Fraction):
            if type(self.source) is not Fraction or self.source < 0:
                raise ValueError(
                    "physical CF cut requires a nonnegative rational source"
                )
            widths = (
                self.source.numerator.bit_length(),
                self.source.denominator.bit_length(),
            )
        elif isinstance(self.source, RootSeed):
            if (
                type(self.source) is not RootSeed
                or type(self.source.degree) is not int
                or not 1 <= self.source.degree <= 64
                or (self.mode != "marked" and self.source.degree != 2)
                or type(self.source.radicand) is not Fraction
                or (self.mode != "marked" and self.source.radicand.denominator != 1)
                or self.source.radicand < 0
                or (self.mode != "marked" and self.source.radicand == 0)
            ):
                raise ValueError(
                    "marked cut requires a root of a nonnegative rational"
                    if self.mode == "marked"
                    else "physical CF cut requires a positive integer square root"
                )
            widths = (
                self.source.radicand.numerator.bit_length(),
                self.source.radicand.denominator.bit_length(),
            )
        elif self.mode == "marked":
            _, widths = _constant_identity(self.source)
        else:
            raise ValueError("physical CF cut requires a rational or quadratic source")
        require_integer(self.cut, "physical cut", 1)
        require_integer(self.source_digits, "continued_fraction_source_digits", 0)
        require_integer(self.coefficients, "continued_fraction_coefficients", 0)
        require_integer(
            self.max_source_digits, "continued_fraction_max_source_digits", 0
        )
        require_integer(self.max_coefficients, "continued_fraction_max_coefficients", 1)
        require_integer(self.max_state_bits, "max_state_bits", 1)
        require_integer(self.max_work, "continued_fraction_max_work", 0)
        if type(self.presentation) is not PresentationOptions:
            raise TypeError("presentation must be PresentationOptions")
        if (
            max(self.cut, self.source_digits) > self.max_source_digits
            or self.coefficients > self.max_coefficients
        ):
            raise BudgetExhausted("physical CF cut exceeds its budget")
        if self.mode == "phase":
            if self.source_digits < self.cut:
                raise ValueError("phase source digits must cover the physical cut")
        elif self.source_digits != self.cut:
            raise ValueError("physical CF source digits must equal the explicit cut")
        if max(widths) > self.max_state_bits:
            raise BudgetExhausted("physical CF source exceeds --max-state-bits")
        source_output_bits = sum(widths)
        if source_output_bits + self.coefficients > self.presentation.max_output_bits:
            raise BudgetExhausted(
                "physical CF source and coefficient demand exceed --max-output-bits"
            )
        radix, _ = _multiply_family(self.family, self.radix, self.multiplier)
        if (
            self.mode is None
            and type(self.source) is Fraction
            and (
                self.source.numerator % self.source.denominator == 0
                or gcd(self.source.denominator, radix) != 1
            )
        ):
            raise ValueError(
                "physical CF cut requires a purely periodic rational fraction"
            )
        if (
            self.presentation.output_base != 10
            or self.presentation.format is OutputFormat.SYMBOLIC
            or not self.presentation.no_value
        ):
            raise ValueError(
                "physical CF cut requires --no-value and value or JSON output"
            )


def _constant_identity(
    source: CertifiedReal,
) -> tuple[dict[str, JsonValue], tuple[int, ...]]:
    from number_compiler.arithmetic.fields.certified_pi import PiOffset
    from number_compiler.arithmetic.fields.certified_real import AffineRoot, EOffset

    if type(source) is PiOffset or type(source) is EOffset:
        return {
            "constant": "pi" if type(source) is PiOffset else "e",
            "offset": source.offset,
        }, (source.offset.bit_length(),)
    if type(source) is AffineRoot:
        return {"a": source.a, "b": source.b, "c": source.c, "d": source.d}, tuple(
            v.bit_length() for v in (source.a, source.b, source.c, source.d)
        )
    raise ValueError("unsupported certified physical source")


def _multiply_family(
    family: FamilyId, radix: int | None = None, multiplier: int | None = None
) -> tuple[int, int]:
    """Resolve geometry from the registered multiply query, not a CLI argument."""
    from number_compiler.api.family_registry import family_spec

    if type(family) is not FamilyId:
        raise ValueError("physical CF requires a registered multiply family")
    spec = family_spec(family)
    query = spec.query_type
    if family is FamilyId.COPRIME_REVERSE_CUT:
        from number_compiler.arithmetic.contracts.coprime_radix import CoprimeRadix

        geometry = CoprimeRadix(
            require_integer(radix, "radix"), require_integer(multiplier, "multiplier")
        )
        radix, multiplier = geometry.radix, geometry.multiplier
    else:
        if radix is not None or multiplier is not None:
            raise ValueError("fixed multiply family cannot override its geometry")
        radix = getattr(query, "radix", None)
        multiplier = getattr(query, "multiplier", None)
    if (
        ObservationId.ARITHMETIC_CONTINUED_FRACTION not in spec.nth_info
        or type(radix) is not int
        or type(multiplier) is not int
        or not 2 <= multiplier < radix
    ):
        raise ValueError("physical CF requires a registered multiply family")
    return radix, multiplier


@dataclass(slots=True)
class _RecordedRationalCut:
    """Capture the same checked issuance consumed by the shared CF reader."""

    source: PairedRationalCFSource
    issued: PairedRationalSecondCut | None = None

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        # A longer period reservation never adds columns to the reversal.
        if source_digits != self.source.max_period:
            raise ValueError("phase reservation differs from source budget")
        self.issued = self.source.issue(self.source.cut)
        return self.issued.lower, self.issued.upper


_CF_BASE_OPTIONS = frozenset(
    {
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
)


@dataclass(frozen=True, slots=True)
class _CFArguments:
    ticks: int
    source_digits: int
    coefficients: int
    max_source_digits: int
    max_coefficients: int
    max_state_bits: int
    presentation: PresentationOptions


def _check_cf_flags(args: argparse.Namespace, extra: frozenset[str]) -> None:
    if set(getattr(args, "_specified", {})) - (
        _CF_BASE_OPTIONS | extra
    ) or args.info != [ObservationId.ARITHMETIC_CONTINUED_FRACTION.value]:
        raise ValueError("CF requires its single observation without mixed options")


def _cf_arguments(
    args: argparse.Namespace,
    bounded_index: Callable[[str, int], int],
    *,
    tick_error: str,
    work_error: str,
    exact_cut: bool = False,
) -> _CFArguments:
    if args.nth is None:
        raise ValueError(tick_error)
    ticks = bounded_index(
        args.nth, require_integer(args.max_index_bits, "max_index_bits", 1)
    )
    if ticks < 1 or (not exact_cut and ticks != 2):
        raise ValueError(tick_error)
    if require_integer(args.max_steps, "max_steps", 0) < ticks:
        raise BudgetExhausted(work_error)
    return _CFArguments(
        ticks,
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


def _rational_cut_cf_request(
    args: argparse.Namespace, bounded_index: Callable[[str, int], int], family: FamilyId
) -> RationalCutCFRequest:
    extra = {
        "continued_fraction_cut_mode",
        "continued_fraction_physical_cut",
        "continued_fraction_max_work",
    }
    if family is FamilyId.COPRIME_REVERSE_CUT:
        extra.update({"radix", "multiplier"})
    _check_cf_flags(args, frozenset(extra))
    mode = getattr(args, "continued_fraction_cut_mode", None)
    exact_cut = mode in ("finite", "marked")
    common = _cf_arguments(
        args,
        bounded_index,
        exact_cut=exact_cut,
        tick_error="physical CF cut requires a positive tick"
        if exact_cut
        else "physical CF cut requires exactly two physical ticks",
        work_error="physical CF cut exceeds --max-steps",
    )
    if args.continued_fraction_max_work is None:
        raise ValueError("physical CF cut requires --continued-fraction-max-work")
    return RationalCutCFRequest(
        Fraction(args.seed)
        if mode in ("phase", "finite") and type(args.seed) is int
        else args.seed,
        args.continued_fraction_physical_cut,
        common.source_digits,
        common.coefficients,
        common.max_source_digits,
        common.max_coefficients,
        common.max_state_bits,
        args.continued_fraction_max_work,
        common.presentation,
        family,
        args.radix if family is FamilyId.COPRIME_REVERSE_CUT else None,
        args.multiplier if family is FamilyId.COPRIME_REVERSE_CUT else None,
        mode=mode,
        ticks=common.ticks,
    )


def execute_rational_cut_cf(request: RationalCutCFRequest) -> int:
    from number_compiler.arithmetic.fields.backward_radix import PairedRationalCFSource
    from number_compiler.arithmetic.fields.certified_cf_interval import (
        CFReadoutBudget,
        read_source_interval,
    )

    budget = CFReadoutBudget(request.max_source_digits, request.max_coefficients)
    radix, multiplier = _multiply_family(
        request.family, request.radix, request.multiplier
    )
    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    if request.mode in ("finite", "marked") or type(request.source) is RootSeed:
        return _execute_exact_cut_cf(request, radix, multiplier, budget)
    source_value = request.source
    if not isinstance(source_value, Fraction):
        raise TypeError("expected rational source")
    source = _RecordedRationalCut(
        PairedRationalCFSource(
            source_value,
            radix,
            multiplier,
            request.cut,
            request.source_digits,
            request.max_state_bits,
            request.max_work,
            eventual=request.mode == "phase",
        )
    )
    result = read_source_interval(
        source, request.source_digits, request.coefficients, budget=budget
    )
    issued = source.issued
    return _emit_cf_observation(
        result,
        budget,
        request.presentation,
        "physical",
        {
            "source": {
                "numerator": source_value.numerator,
                "denominator": source_value.denominator,
            },
            "topology": "finite_radix_cut_phase",
            **(
                {"radix": radix, "multiplier": multiplier}
                if request.family is FamilyId.COPRIME_REVERSE_CUT
                else {}
            ),
            "cut": request.cut,
            "phase": None if issued is None else issued.first.phase,
            **(
                {
                    "preperiod": None
                    if issued is None
                    else issued.first.source.preperiod,
                    "period_length": None
                    if issued is None
                    else len(issued.first.source.period),
                }
                if request.mode == "phase"
                else {}
            ),
            "first_width": None if issued is None else issued.first.first_width,
            "first_side": None if issued is None else issued.first.approach,
            "endpoint_side": None if issued is None else issued.endpoint_side,
            "work_used": 0 if issued is None else issued.work_used,
        },
        family=request.family,
        source_output_bits=(
            source_value.numerator.bit_length() + source_value.denominator.bit_length()
        ),
    )


def _execute_exact_cut_cf(
    request: RationalCutCFRequest, radix: int, multiplier: int, budget: CFReadoutBudget
) -> int:
    from number_compiler.arithmetic.fields.certified_cf_interval import (
        read_source_interval,
    )
    from number_compiler.arithmetic.fields.quadratic_physical_cut import (
        QuadraticCutCFSource,
    )
    from number_compiler.arithmetic.fields.rational_physical_cut import (
        RationalPhysicalCFSource,
    )
    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    args = (
        radix,
        multiplier,
        request.cut,
        request.max_state_bits,
        request.max_work,
        request.ticks,
    )
    identity: dict[str, JsonValue]
    source: RationalPhysicalCFSource | QuadraticCutCFSource
    if isinstance(request.source, Fraction):
        value = request.source
        identity = {"numerator": value.numerator, "denominator": value.denominator}
        bits = value.numerator.bit_length() + value.denominator.bit_length()
        topology = "finite_rational_radix_cut"
        source = RationalPhysicalCFSource(value, *args)
    elif request.mode == "marked":
        topology = "finite_real_radix_cut"
        if isinstance(request.source, RootSeed):
            root = request.source.radicand
            identity = {
                "degree": request.source.degree,
                "numerator": root.numerator,
                "denominator": root.denominator,
            }
            bits = root.numerator.bit_length() + root.denominator.bit_length()
            source = QuadraticCutCFSource(root, *args, degree=request.source.degree)
        else:
            identity, widths = _constant_identity(request.source)
            bits = sum(widths)
            source = QuadraticCutCFSource(request.source, *args)
    elif isinstance(request.source, RootSeed):
        radicand = request.source.radicand.numerator
        identity = {"radicand": radicand, "degree": 2}
        bits = radicand.bit_length()
        topology = "finite_quadratic_radix_cut"
        source = QuadraticCutCFSource(radicand, *args)
    else:
        raise TypeError("expected finite physical source")
    result = read_source_interval(
        source, request.source_digits, request.coefficients, budget=budget
    )
    issued = source.issued
    return _emit_cf_observation(
        result,
        budget,
        request.presentation,
        "physical",
        {
            "source": identity,
            "topology": topology,
            "radix": radix,
            "multiplier": multiplier,
            "cut": request.cut,
            "skipped_ticks": 0 if issued is None else issued.skipped_ticks,
            "source_width": None if issued is None else issued.source_width,
            "first_width": None if issued is None else issued.first_width,
            "endpoint_side": None if issued is None else "exact",
            "work_used": 0 if issued is None else issued.work_used,
        },
        family=request.family,
        ticks=request.ticks,
        source_output_bits=bits,
    )


def y1_cf_request(
    args: argparse.Namespace,
    bounded_index: Callable[[str, int], int],
    family: FamilyId = FamilyId.DOUBLE_REVERSE,
) -> Y1CFRequest | RationalCutCFRequest:
    """Reject other sources, coordinates, mixed observations and unfunded work."""
    if "continued_fraction_physical_cut" in getattr(args, "_specified", {}):
        return _rational_cut_cf_request(args, bounded_index, family)
    _check_cf_flags(args, frozenset())
    if family is not FamilyId.DOUBLE_REVERSE:
        raise ValueError("physical CF cut is required for this family")
    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    if (
        not isinstance(args.seed, RootSeed)
        or args.seed.degree != 2
        or args.seed.radicand != Fraction(8)
    ):
        raise ValueError("Y1 CF requires the exact sqrt(8) source")
    common = _cf_arguments(
        args,
        bounded_index,
        tick_error="Y1 CF requires exactly two physical ticks",
        work_error="Y1 CF physical tick budget exceeded",
    )
    return Y1CFRequest(
        common.source_digits,
        common.coefficients,
        common.max_source_digits,
        common.max_coefficients,
        common.max_state_bits,
        common.presentation,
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
    return _emit_cf_observation(
        result, budget, request.presentation, "Y1", {"source": "sqrt(8)"}
    )


def _emit_cf_observation(
    result: GuardedCFInterval,
    budget: CFReadoutBudget,
    presentation: PresentationOptions,
    label: str,
    source_info: dict[str, JsonValue],
    *,
    family: FamilyId = FamilyId.DOUBLE_REVERSE,
    ticks: int = 2,
    source_output_bits: int = 0,
) -> int:
    if (
        source_output_bits
        + sum(max(1, abs(value).bit_length()) for value in result.coefficients)
        > presentation.max_output_bits
    ):
        raise BudgetExhausted(f"{label} CF coefficients exceed --max-output-bits")
    info: dict[str, dict[str, JsonValue]] = {
        ObservationId.ARITHMETIC_CONTINUED_FRACTION.value: {
            "coefficients": list(result.coefficients),
            "complete": result.complete,
            "source_digits": budget.source_digits,
            "requested_coefficients": budget.coefficients,
            "ticks": ticks,
            **source_info,
        }
    }
    packet = query_result(
        family=family.value,
        index=ticks,
        index_unit=IndexUnit.ITERATIONS.value,
        output_base=10,
        value=None,
        info=info,
    )
    rendered = json.dumps(json_integers(packet), sort_keys=True)
    if presentation.format is OutputFormat.JSON:
        print(rendered)
    else:
        print(rendered, file=sys.stderr)
    return 0 if result.complete else 3
