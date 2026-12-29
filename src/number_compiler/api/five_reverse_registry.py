"""Metadata-only registration for the decimal five-reversal family."""

from dataclasses import fields, replace

from number_compiler.api.cli_types import FiveReverseObservationOptions
from number_compiler.api.continued_fraction_options import PHYSICAL_CF_OPTIONS
from number_compiler.api.family_types import (
    SPATIAL_BAND_FIELDS,
    SPATIAL_BAND_OPTIONS,
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
    ObservationValueBinding,
    SizeBound,
)
from number_compiler.api.matrix_contracts import (
    MatrixCapability,
    MatrixCoordinate,
    MatrixKind,
    MatrixLaw,
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
    OptionSpec,
    option_default,
)
from number_compiler.api.observation_views import ObservationView as View
from number_compiler.api.observation_views import ViewSpec
from number_compiler.api.query_types import FiveReverseTermQuery
from number_compiler.api.radix_seed_options import MULTIPLY_SEED, RADIX_WORK_OPTIONS
from number_compiler.api.reversal_phase import PHASE_FIELDS, PHASE_OPTIONS

_QUOTIENT_OPTIONS = {
    "arithmetic_modular_places": (
        ObservationId.ARITHMETIC_MODULAR,
        "number of base-five places in the digit-field residue",
    ),
    "temporal_closed_form_places": (
        ObservationId.TEMPORAL_CLOSED_FORM,
        "decimal precision of the unnormalized H action",
    ),
    "temporal_closed_form_digits": (
        ObservationId.TEMPORAL_CLOSED_FORM,
        "physical low digits demanded from the normalized H action",
    ),
}


def five_reverse_spec(modulus: OptionSpec, dyadic_bits: OptionSpec) -> FamilySpec:
    """Bind the family to the registry-owned modular option declaration."""
    quotient_options = tuple(
        (
            field.name,
            OptionSpec(
                option_default(field.default),
                (_QUOTIENT_OPTIONS[field.name][0],),
                name=field.name,
                help=_QUOTIENT_OPTIONS[field.name][1],
            ),
        )
        for field in fields(FiveReverseObservationOptions)
        if field.name in _QUOTIENT_OPTIONS
    )
    spatial_options = tuple(
        (
            name,
            replace(
                option,
                information=(
                    ObservationId.SPATIAL_DIGIT_BAND,
                    ObservationId.SPATIAL_HERMITE,
                ),
            ),
        )
        for name, option in SPATIAL_BAND_OPTIONS
    )
    return FamilySpec(
        FamilyCapability(
            IndexUnit.ITERATIONS,
            ("seed",),
            (
                ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                ObservationId.METRICS,
                ObservationId.TEMPORAL_BANK,
                ObservationId.TEMPORAL_SCC,
                ObservationId.ARITHMETIC_MODULAR,
                ObservationId.ARITHMETIC_HASSE,
                ObservationId.TEMPORAL_CLOSED_FORM,
                ObservationId.TEMPORAL_MATRIX,
                ObservationId.SPATIAL_DIGIT_BAND,
                ObservationId.SPATIAL_HERMITE,
            ),
        ),
        FiveReverseTermQuery,
        AdapterBinding("number_compiler.api.projections.five_reverse", "project"),
        ObservationAdapterBinding(
            "number_compiler.api.five_reverse_observation",
            "prepare_noop",
            "admit",
            "observe",
        ),
        views=(
            ViewSpec(
                View.DYADIC,
                "five-reversal-dyadic-residue",
                "physical-recurrence-ticks",
                "power-of-two",
                "completed-source",
                options=("dyadic_bits",),
            ),
            ViewSpec(
                View.ENDPOINT_RESIDUE,
                "five-reversal-mod45",
                "physical-recurrence-ticks",
                "divisor-of-45",
                "finite-residue",
                default=True,
                options=("modulus",),
            ),
            ViewSpec(
                View.DIGIT_FIELD,
                "fivefold-digit-field",
                "physical-recurrence-ticks",
                "base-five-places",
                "digit-field",
                options=("arithmetic_modular_places",),
            ),
            ViewSpec(
                View.CLOSED_ENDPOINT,
                "unnormalized-reflected-h",
                "physical-recurrence-ticks",
                "decimal-places",
                "bounded-projection",
                default=True,
                options=("temporal_closed_form_places", "temporal_closed_form_digits"),
            ),
        ),
        output_bound=SizeBound.MULTIPLY_REVERSE,
        term_observation=ObservationValueBinding(
            FiveReverseObservationOptions,
            (
                "modulus",
                "dyadic_bits",
                *_QUOTIENT_OPTIONS,
                *PHASE_FIELDS,
                *SPATIAL_BAND_FIELDS,
            ),
        ),
        observer_options=(
            *PHYSICAL_CF_OPTIONS,
            *RADIX_WORK_OPTIONS,
            MULTIPLY_SEED,
            ("modulus", modulus),
            ("dyadic_bits", dyadic_bits),
            *quotient_options,
            *PHASE_OPTIONS,
            *spatial_options,
        ),
        matrix=MatrixCapability(
            "number_compiler.api.five_reverse_observation",
            "matrix",
            MatrixCoordinate.LOW_BORDER,
            4096,
            0,
            default_coordinate=None,
            law=MatrixLaw.GUARDED_REVERSAL_PORT,
            max_trace_steps=128,
            ordered_kinds=(MatrixKind.DIGIT_BAND,),
        ),
    )
