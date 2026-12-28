"""Metadata-only registration for the decimal doubling reversal family."""

from collections.abc import Mapping
from dataclasses import replace

from number_compiler.api.cli_types import DoubleReverseObservationOptions
from number_compiler.api.continued_fraction_options import (
    CONTINUED_FRACTION_MAX_COEFFICIENTS,
)
from number_compiler.api.family_observation_views import family_observation_views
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
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
    OptionSpec,
    OptionValueKind,
)
from number_compiler.api.query_types import DoubleReverseTermQuery
from number_compiler.api.radix_seed_options import MULTIPLY_SEED
from number_compiler.api.reversal_phase import PHASE_FIELDS, PHASE_OPTIONS
from number_compiler.arithmetic.contracts.family_identity import FamilyId


def double_reverse_spec(
    dyadic_bits: OptionSpec, common_options: Mapping[str, OptionSpec]
) -> FamilySpec:
    """Bind doubling reversal to the shared dyadic and spatial options."""
    return FamilySpec(
        FamilyCapability(
            IndexUnit.ITERATIONS,
            ("seed",),
            (
                ObservationId.METRICS,
                ObservationId.TEMPORAL_MATRIX,
                ObservationId.TEMPORAL_CLOSED_FORM,
                ObservationId.ARITHMETIC_HASSE,
                ObservationId.ARITHMETIC_MODULAR,
                ObservationId.TEMPORAL_ACCUMULATOR,
                ObservationId.TEMPORAL_CLOCK,
                ObservationId.TEMPORAL_CARRY_SAFETY,
                ObservationId.TEMPORAL_SCC,
                ObservationId.SPATIAL_STENCIL,
                ObservationId.SPATIAL_DIGIT_BAND,
                ObservationId.SPATIAL_HERMITE,
                ObservationId.TEMPORAL_BANK,
                ObservationId.TEMPORAL_OPEN_RING,
                ObservationId.TEMPORAL_BIRTH_LAYERS,
                ObservationId.SPATIAL_PAIR_BANK,
                ObservationId.SPATIAL_BANK_MORPHISM,
                ObservationId.SPATIAL_BANK_WINDOW,
                ObservationId.TEMPORAL_GRAMMAR,
                ObservationId.TEMPORAL_RADIX_WALSH,
                ObservationId.ARITHMETIC_RADIX25_SHIFT,
                ObservationId.ARITHMETIC_CONTINUED_FRACTION,
            ),
        ),
        DoubleReverseTermQuery,
        AdapterBinding("number_compiler.api.projections.double_reverse", "project"),
        ObservationAdapterBinding(
            "number_compiler.api.double_reverse_observation",
            "prepare_noop",
            "admit",
            "observe",
        ),
        palindrome_search=True,
        views=family_observation_views(FamilyId.DOUBLE_REVERSE),
        term_observation=ObservationValueBinding(
            DoubleReverseObservationOptions,
            (
                *PHASE_FIELDS,
                *SPATIAL_BAND_FIELDS,
                "dyadic_bits",
                "modulus",
                "stencil_position",
                "pair_bank_position",
                "bank_morphism_count",
                "grammar_position",
                "grammar_period",
                "radix_places",
                "walsh_start",
                "open_ring_lookback",
                "period_samples",
                "defect_digits",
                "period_stride",
                "period_depth",
                "period_max_lag",
                "period_drivers",
                "prefix_horizon",
            ),
        ),
        observer_options=(
            MULTIPLY_SEED,
            *PHASE_OPTIONS,
            CONTINUED_FRACTION_MAX_COEFFICIENTS,
            *(
                (
                    name,
                    OptionSpec(
                        default,
                        (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                        help=help_text,
                    ),
                )
                for name, default, help_text in (
                    (
                        "continued_fraction_source_digits",
                        None,
                        "decimal source digits for the sqrt(8) Y1 CF",
                    ),
                    (
                        "continued_fraction_coefficients",
                        None,
                        "number of guarded Y1 CF coefficients",
                    ),
                    (
                        "continued_fraction_max_source_digits",
                        512,
                        "maximum charged source digits",
                    ),
                    (
                        "continued_fraction_physical_cut",
                        None,
                        "explicit radix-fraction cut for a physical rational CF bracket",
                    ),
                    (
                        "continued_fraction_max_work",
                        None,
                        "maximum work for the explicit physical rational CF cut",
                    ),
                )
            ),
            *(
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
            ),
            ("dyadic_bits", dyadic_bits),
            (
                "prefix_horizon",
                OptionSpec(
                    128,
                    (
                        ObservationId.TEMPORAL_CLOSED_FORM,
                        ObservationId.TEMPORAL_CLOCK,
                    ),
                    flag_name="temporal_prefix_horizon",
                    help="maximum exact chronological prefix before dyadic powering",
                ),
            ),
            (
                "period_samples",
                OptionSpec(
                    0,
                    (
                        ObservationId.TEMPORAL_CLOSED_FORM,
                        ObservationId.TEMPORAL_CLOCK,
                    ),
                    flag_name="temporal_period_samples",
                    help="number of four-phase center samples (0 omits scan)",
                ),
            ),
            (
                "defect_digits",
                OptionSpec(
                    0,
                    (
                        ObservationId.TEMPORAL_CLOCK,
                        ObservationId.TEMPORAL_CLOSED_FORM,
                    ),
                    flag_name="temporal_defect_digits",
                    help="decimal suffix digits in a joined four-symbol carry-defect clock",
                ),
            ),
            (
                "period_stride",
                OptionSpec(
                    1,
                    (
                        ObservationId.TEMPORAL_CLOSED_FORM,
                        ObservationId.TEMPORAL_CLOCK,
                    ),
                    flag_name="temporal_period_stride",
                    help="spacing in four-generation blocks",
                ),
            ),
            (
                "period_depth",
                OptionSpec(
                    2,
                    (ObservationId.TEMPORAL_CLOSED_FORM,),
                    flag_name="temporal_period_depth",
                    help="maximum inward center-window radius",
                ),
            ),
            (
                "period_max_lag",
                OptionSpec(
                    16,
                    (
                        ObservationId.TEMPORAL_CLOSED_FORM,
                        ObservationId.TEMPORAL_CLOCK,
                    ),
                    flag_name="temporal_period_max_lag",
                    help="maximum sampled lag to check for finite-window returns",
                ),
            ),
            (
                "period_drivers",
                OptionSpec(
                    False,
                    (ObservationId.TEMPORAL_CLOSED_FORM,),
                    value_kind=OptionValueKind.BOOLEAN,
                    flag_name="temporal_period_drivers",
                    help="also certify actual four-tick carry/F5 center drivers",
                ),
            ),
            (
                "open_ring_lookback",
                OptionSpec(
                    8,
                    (
                        ObservationId.TEMPORAL_OPEN_RING,
                        ObservationId.TEMPORAL_BIRTH_LAYERS,
                    ),
                    flag_name="temporal_open_ring_lookback",
                ),
            ),
            (
                "modulus",
                replace(
                    common_options["modulus"],
                    information=(ObservationId.TEMPORAL_CLOSED_FORM,),
                    default=None,
                    flag_name="temporal_closed_form_modulus",
                ),
            ),
            (
                "stencil_position",
                OptionSpec(
                    0,
                    (ObservationId.SPATIAL_STENCIL,),
                    flag_name="spatial_stencil_position",
                ),
            ),
            (
                "pair_bank_position",
                replace(
                    common_options["pair_bank_position"],
                    information=(
                        ObservationId.SPATIAL_PAIR_BANK,
                        ObservationId.SPATIAL_BANK_MORPHISM,
                        ObservationId.SPATIAL_BANK_WINDOW,
                        ObservationId.TEMPORAL_OPEN_RING,
                    ),
                ),
            ),
            (
                "bank_morphism_count",
                replace(
                    common_options["bank_morphism_count"],
                    information=(
                        ObservationId.SPATIAL_BANK_MORPHISM,
                        ObservationId.SPATIAL_BANK_WINDOW,
                        ObservationId.TEMPORAL_OPEN_RING,
                        ObservationId.TEMPORAL_BIRTH_LAYERS,
                    ),
                ),
            ),
            (
                "grammar_position",
                OptionSpec(
                    0,
                    (
                        ObservationId.TEMPORAL_GRAMMAR,
                        ObservationId.TEMPORAL_RADIX_WALSH,
                    ),
                    flag_name="temporal_grammar_position",
                ),
            ),
            (
                "grammar_period",
                replace(
                    common_options["grammar_period"],
                    information=(
                        ObservationId.TEMPORAL_GRAMMAR,
                        ObservationId.TEMPORAL_RADIX_WALSH,
                        ObservationId.SPATIAL_BANK_MORPHISM,
                    ),
                ),
            ),
            (
                "radix_places",
                OptionSpec(
                    8,
                    (
                        ObservationId.ARITHMETIC_RADIX25_SHIFT,
                        ObservationId.TEMPORAL_RADIX_WALSH,
                    ),
                    flag_name="arithmetic_radix_places",
                ),
            ),
            (
                "walsh_start",
                OptionSpec(
                    0,
                    (ObservationId.TEMPORAL_RADIX_WALSH,),
                    flag_name="temporal_walsh_start",
                ),
            ),
        ),
        output_bound=SizeBound.MULTIPLY_REVERSE,
        matrix=MatrixCapability(
            "number_compiler.api.matrix_observation",
            "double_reverse_transfer",
            MatrixCoordinate.PAIR_DEPTH,
            4096,
            16,
            step_multiple=2,
            minimum_coordinate=1,
            max_trace_steps=128,
            ordered_kinds=(MatrixKind.DIGIT_BAND,),
            digit_band_step_multiple=4,
        ),
    )
