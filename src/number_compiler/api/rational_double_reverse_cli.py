"""Command presentation for exact radix-marked 2rev10 values."""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.observation_types import OutputFormat
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.morphism_core import AffineCocycle

if TYPE_CHECKING:
    import argparse
    from fractions import Fraction

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.fields.certified_real import CertifiedReal


def normalize_reverse_add_source(
    source: object, max_state_bits: int
) -> Fraction | None:
    """Reduce exact rational roots to the existing rational source boundary."""
    from fractions import Fraction

    from number_compiler.sequences.double_reverse.radix_window import (
        RootSeed,
        exact_root,
    )

    if isinstance(source, Fraction):
        return source
    if isinstance(source, RootSeed):
        return exact_root(
            source.radicand, source.degree, max_state_bits, label="reverse-add"
        )
    return None


@dataclass(frozen=True, slots=True)
class RationalDoubleReverseRequest:
    seed: Fraction
    index: int
    presentation: PresentationOptions
    max_steps: int
    max_state_bits: int
    family: FamilyId = FamilyId.DOUBLE_REVERSE
    base: int = 10
    band: tuple[int, int] | None = None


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
        raise ValueError(
            f"noninteger {request.family.value} supports value or JSON output"
        )
    compiler = NumberCompiler(max_cached_terms=0, shared_cache=shared_cache)
    if request.band is not None:
        start, count = request.band
        radix = _band_radix(request, count)
        digits = compiler.rational_reverse_band(
            request.seed,
            request.index,
            start,
            count,
            request.family,
            base=_source_base(request),
            max_steps=request.max_steps,
            max_state_bits=request.max_state_bits,
        )
        return _publish_band(request, radix, start, digits)
    if request.family is FamilyId.REVERSE_ADD:
        value = compiler.nth_rational_reverse_add(
            request.seed,
            request.index,
            request.base,
            max_steps=request.max_steps,
            max_state_bits=request.max_state_bits,
        )
    else:
        value = compiler.nth_rational_reverse(
            request.seed,
            request.index,
            request.family,
            max_steps=request.max_steps,
            max_state_bits=request.max_state_bits,
        )
    bits = value.numerator.bit_length()
    if value.denominator != 1:
        bits += value.denominator.bit_length()
    if bits > presentation.max_output_bits:
        raise BudgetExhausted(
            f"rational {request.family.value} value exceeds --max-output-bits"
        )
    rendered = radix_string(value.numerator, presentation.output_base)
    if value.denominator != 1:
        rendered += "/" + radix_string(value.denominator, presentation.output_base)
    if presentation.format is OutputFormat.JSON:
        packet = query_result(
            family=request.family.value,
            index=request.index,
            index_unit=IndexUnit.ITERATIONS.value,
            output_base=presentation.output_base,
            value=rendered,
            info={},
        )
        print(json.dumps(json_integers(packet), sort_keys=True))
    else:
        print(rendered)
    return 0


def real_default_window(source: CertifiedReal, ticks: int) -> tuple[int, int]:
    """Cover the integer anchor, all possible tick growth, and 16 fractional digits."""
    from number_compiler.arithmetic.fields.certified_real import whole_bound

    width = whole_bound(source).bit_length() + ticks
    if width + 16 > 4096:
        raise ValueError("real default window exceeds the digit bound")
    return 1 - width, width + 16


@dataclass(frozen=True, slots=True)
class SquareRootDoubleReverseRequest:
    """An irrational source band; degree is ignored for a certified real source."""

    radicand: Fraction | CertifiedReal
    index: int
    presentation: PresentationOptions
    max_steps: int
    max_state_bits: int
    start: int
    count: int
    degree: int = 2
    family: FamilyId = FamilyId.DOUBLE_REVERSE
    max_work: int = 1_000_000


def execute_square_root_double_reverse(
    request: SquareRootDoubleReverseRequest, *, shared_cache: bool
) -> int:
    from number_compiler.api.number_api import NumberCompiler

    if request.presentation.format is OutputFormat.SYMBOLIC:
        if request.family is FamilyId.DOUBLE_REVERSE:
            raise ValueError("square-root 2rev10 supports a decimal band or JSON")
        raise ValueError(f"root {request.family.value} supports a radix band or JSON")
    count = request.count
    radix = _band_radix(request, count)
    digits = NumberCompiler(
        max_cached_terms=0, shared_cache=shared_cache
    ).root_reverse_band(
        request.radicand,
        request.degree,
        request.index,
        request.start,
        count,
        request.family,
        max_steps=request.max_steps,
        max_state_bits=request.max_state_bits,
        max_work=request.max_work,
    )
    return _publish_band(request, radix, request.start, digits)


def _source_base(
    request: RationalDoubleReverseRequest | SquareRootDoubleReverseRequest,
) -> int | None:
    if (
        isinstance(request, RationalDoubleReverseRequest)
        and request.family is FamilyId.REVERSE_ADD
    ):
        return request.base
    return None


def _band_radix(
    request: RationalDoubleReverseRequest | SquareRootDoubleReverseRequest,
    count: int,
) -> int:
    from number_compiler.api.radix_reverse_domain import (
        marked_band_radix,
        radix_reverse_digit_bits,
    )
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    radix = marked_band_radix(request.family, _source_base(request))
    count = require_integer(count, "radix window count", 1, 4096)
    if count * radix_reverse_digit_bits(radix) > request.presentation.max_output_bits:
        raise BudgetExhausted(
            f"{request.family.value} digit band exceeds --max-output-bits"
        )
    return radix


def _publish_band(
    request: RationalDoubleReverseRequest
    | SquareRootDoubleReverseRequest
    | MarkedReverseRequest,
    radix: int,
    start: int,
    digits: tuple[int, ...],
) -> int:
    import sys

    from number_compiler.api.json_output import json_integers
    from number_compiler.api.observation_types import IndexUnit, ObservationId
    from number_compiler.api.output_schema import JsonValue, query_result

    info: dict[str, dict[str, JsonValue]] = {
        ObservationId.SPATIAL_DIGIT_BAND.value: {
            "digits": list(digits),
            "start": start,
            "coordinate": "radix_relative_left_to_right",
        },
    }
    if isinstance(request, MarkedReverseRequest):
        state = request.state
        action = request.action
        info[ObservationId.SPATIAL_DIGIT_BAND.value].update(
            source=state.source_label(),
            backward_source=state.backward_source.value,
            tick=state.tick,
            coefficient=action.multiplier,
            offset=action.addend,
        )
        if request.shift:
            info[ObservationId.SPATIAL_DIGIT_BAND.value]["denominator"] = 2
    if request.presentation.format is OutputFormat.JSON:
        packet = query_result(
            family=request.family.value,
            index=request.index,
            index_unit=IndexUnit.ITERATIONS.value,
            output_base=radix,
            value=None,
            info=info,
        )
        print(json.dumps(json_integers(packet), sort_keys=True))
    else:
        print(json.dumps(json_integers(info), sort_keys=True), file=sys.stderr)
    return 0


@dataclass(frozen=True, slots=True)
class MarkedReverseRequest:
    state: MarkedReverseAction
    band: tuple[int, int]
    presentation: PresentationOptions
    max_steps: int
    max_state_bits: int
    max_work: int
    action: AffineCocycle[int] = field(init=False)
    shift: int = field(init=False)
    _read: Callable[[], tuple[int, ...]] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        action, shift, read = self.state.resolve_band(
            *self.band,
            max_steps=self.max_steps,
            max_state_bits=self.max_state_bits,
            max_work=self.max_work,
        )
        object.__setattr__(self, "action", action)
        object.__setattr__(self, "shift", shift)
        object.__setattr__(self, "_read", read)

    def read_band(self) -> tuple[int, ...]:
        """Read the preflighted band using its bound source and action."""
        return self._read()

    @property
    def family(self) -> FamilyId:
        return FamilyId.REVERSE_ADD

    @property
    def index(self) -> int:
        return self.state.tick


def marked_reverse_request(
    args: argparse.Namespace, band: tuple[int, int]
) -> MarkedReverseRequest:
    from number_compiler.api.marked_reverse import MarkedReverseAction

    allowed = {
        "seed",
        "base",
        "backward_source",
        "nth",
        "format",
        "max_index_bits",
        "max_output_bits",
        "max_radix_work",
        "max_state_bits",
        "max_steps",
        "spatial_band_start",
        "spatial_band_count",
        "no_value",
    }
    if set(args._specified) - allowed or args.format == OutputFormat.SYMBOLIC:
        raise ValueError("unsupported option for a marked binary band")
    state = MarkedReverseAction(
        args.seed, args.base, args.backward_source, args._admitted_nth
    )
    work = 1_000_000 if args.max_radix_work is None else args.max_radix_work
    return MarkedReverseRequest(
        state,
        band,
        PresentationOptions(
            format=OutputFormat(args.format),
            output_base=args.base,
            max_output_bits=args.max_output_bits,
            no_value=True,
        ),
        args.max_steps,
        args.max_state_bits,
        work,
    )


def execute_marked_reverse(request: MarkedReverseRequest) -> int:
    start, _count = request.band
    digits = request.read_band()
    return _publish_band(request, request.state.base, start, digits)
