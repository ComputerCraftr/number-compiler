"""Metadata-only Antihydra declaration for the canonical family registry."""

from dataclasses import replace

from number_compiler.api.cli_types import AntihydraObservationOptions
from number_compiler.api.family_observation_views import (
    NORMALIZED_RESIDUE_OPTIONS,
    family_observation_views,
)
from number_compiler.api.family_types import (
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
    ObservationValueBinding,
    SizeBound,
)
from number_compiler.api.matrix_contracts import (
    MatrixCapability,
    MatrixCoordinate,
    MatrixLaw,
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
    OptionSpec,
    OptionValueKind,
)
from number_compiler.api.query_types import AntihydraTermQuery
from number_compiler.arithmetic.contracts.family_identity import FamilyId


def antihydra_spec(common_options: tuple[tuple[str, OptionSpec], ...]) -> FamilySpec:
    """Reuse the registry's shared spatial and arithmetic option declarations."""
    return FamilySpec(
        FamilyCapability(
            IndexUnit.MACRO_RETURNS_AFTER_STARTUP,
            (),
            (
                ObservationId.METRICS,
                ObservationId.TEMPORAL_MATRIX,
                ObservationId.ARITHMETIC_RAW_SUFFIX,
                ObservationId.SAFETY_SEED_EXCLUSION,
                ObservationId.SAFETY_SEED_COUNT,
                ObservationId.SAFETY_SEED_RANGE,
                ObservationId.ARITHMETIC_BORROW_SPAN,
                ObservationId.SAFETY_LEDGER,
                ObservationId.SAFETY_CERTIFICATE,
                ObservationId.TEMPORAL_CLOCK,
                ObservationId.ARITHMETIC_MODULAR,
                ObservationId.SPATIAL_TAPE,
                ObservationId.ARITHMETIC_TWISTED,
                ObservationId.TEMPORAL_SPACETIME,
                ObservationId.TEMPORAL_DIAGONAL_CARRY,
                ObservationId.ARITHMETIC_HASSE,
                ObservationId.ARITHMETIC_GAIN_HASSE,
                ObservationId.ARITHMETIC_NORMALIZED_RESIDUE,
                ObservationId.ARITHMETIC_HENSEL,
                ObservationId.ARITHMETIC_MAHLER,
                ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                ObservationId.TEMPORAL_MACRO,
                ObservationId.ARITHMETIC_TROPICAL,
                ObservationId.ARITHMETIC_FACTOR,
            ),
        ),
        AntihydraTermQuery,
        AdapterBinding("number_compiler.api.projections.antihydra", "project"),
        ObservationAdapterBinding(
            "number_compiler.api.antihydra_adapters",
            "prepare_antihydra",
            "admit_antihydra",
            "observe_antihydra",
        ),
        description=(
            "antihydra: --nth selects an arithmetic return; term zero is the seed."
        ),
        views=family_observation_views(FamilyId.ANTIHYDRA),
        output_bound=SizeBound.ANTIHYDRA,
        term_observation=ObservationValueBinding(
            AntihydraObservationOptions,
            (
                "modulus",
                "width",
                "sign",
                "precision",
                "time_width",
                "time_sign",
                "max_observer_terms",
                "safety_horizon",
                "fractional_tail",
                "temporal_macro_copies",
                "continued_fraction_band",
                "continued_fraction_face_sums",
                "continued_fraction_temporal_band",
                "continued_fraction_defect",
                "continued_fraction_exact_count",
                "continued_fraction_complete_rows",
                "continued_fraction_covector",
                "continued_fraction_polynomial",
                "continued_fraction_rotor",
                "continued_fraction_max_coefficients",
                "physical_certificate",
                "seed_bits",
                "exit_limit",
                "suffix_width",
                "suffix_split",
                "borrow_cut",
                "borrow_width",
                "gain_order",
                "gain_bits",
                "gain_coordinate",
                "gain_max_work",
                "normalized_steps",
                "normalized_bits",
            ),
        ),
        observer_options=tuple(
            (
                name,
                replace(
                    option,
                    information=(
                        *option.information,
                        ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                    ),
                ),
            )
            if name == "modulus"
            else (name, option)
            for name, option in common_options
        )
        + (
            (
                "exit_limit",
                OptionSpec(
                    190,
                    (ObservationId.SAFETY_SEED_EXCLUSION,),
                    help="last finite guard depth to check (default 190)",
                ),
            ),
            (
                "seed_bits",
                OptionSpec(
                    None,
                    (
                        ObservationId.SAFETY_SEED_EXCLUSION,
                        ObservationId.SAFETY_SEED_COUNT,
                        ObservationId.SAFETY_SEED_RANGE,
                    ),
                    help="positive centered seeds strictly below 2^BITS, with --nth as finite depth",
                ),
            ),
            (
                "suffix_width",
                OptionSpec(
                    7,
                    (ObservationId.ARITHMETIC_RAW_SUFFIX,),
                    help="padded low decimal digits of raw 15^nth (7..128)",
                ),
            ),
            (
                "suffix_split",
                OptionSpec(
                    1,
                    (ObservationId.ARITHMETIC_RAW_SUFFIX,),
                    help="interior carry cut counted from the units end",
                ),
            ),
            (
                "borrow_cut",
                OptionSpec(
                    0,
                    (ObservationId.ARITHMETIC_BORROW_SPAN,),
                    help="low bit position of the signed binary cut of the scaled physical value",
                ),
            ),
            (
                "borrow_width",
                OptionSpec(
                    1,
                    (ObservationId.ARITHMETIC_BORROW_SPAN,),
                    help="number of bits in the cut and each receiving carry",
                ),
            ),
        )
        + NORMALIZED_RESIDUE_OPTIONS
        + (
            (
                "gain_max_work",
                OptionSpec(
                    1_000_000,
                    (ObservationId.ARITHMETIC_GAIN_HASSE,),
                    flag_name="arithmetic_gain_max_work",
                    help="upper bound on charged gain receiver work units",
                ),
            ),
            (
                "gain_order",
                OptionSpec(
                    0,
                    (ObservationId.ARITHMETIC_GAIN_HASSE,),
                    flag_name="arithmetic_gain_order",
                    help="selected gain-variable Hasse coefficient order",
                ),
            ),
            (
                "gain_bits",
                OptionSpec(
                    32,
                    (ObservationId.ARITHMETIC_GAIN_HASSE,),
                    flag_name="arithmetic_gain_bits",
                    help="gain coefficient precision in binary bits",
                ),
            ),
            (
                "gain_coordinate",
                OptionSpec(
                    "total",
                    (ObservationId.ARITHMETIC_GAIN_HASSE,),
                    value_kind=OptionValueKind.CHOICE,
                    choices=("total", "excess"),
                    flag_name="arithmetic_gain_coordinate",
                    help="scaled numerator of the total H or the excess H−8",
                ),
            ),
            (
                "physical_certificate",
                OptionSpec(
                    None,
                    (ObservationId.SAFETY_CERTIFICATE,),
                    value_kind=OptionValueKind.PATH,
                    help="independently verify a finite physical Antihydra certificate file",
                ),
            ),
            (
                "safety_horizon",
                OptionSpec(
                    None,
                    (
                        ObservationId.SAFETY_LEDGER,
                        ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                    ),
                    help="finite physical safety ticks, from 0 through 4096",
                ),
            ),
            (
                "fractional_tail",
                OptionSpec(
                    None,
                    (ObservationId.SAFETY_LEDGER, ObservationId.TEMPORAL_MACRO),
                    value_kind=OptionValueKind.RATIONAL,
                    help="exact fractional inlet P/Q for the selected endpoint",
                ),
            ),
            (
                "temporal_macro_copies",
                OptionSpec(None, (ObservationId.TEMPORAL_MACRO,)),
            ),
            (
                "continued_fraction_band",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.BIG_INTEGER_VECTOR,
                    help="diagonal band coordinates N,CUT,WIDTH,ROWS",
                ),
            ),
            (
                "continued_fraction_face_sums",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.BIG_INTEGER_VECTOR,
                    help="pow5 Hasse sums N,K,S,FACE (25 for all, modulus 65537)",
                ),
            ),
            (
                "continued_fraction_temporal_band",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.BIG_INTEGER_VECTOR,
                    help="fixed-cut temporal band N,CUT,WIDTH,ROWS (matrix modulus 5 or 25)",
                ),
            ),
            *(
                (
                    name,
                    OptionSpec(
                        None,
                        (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                        value_kind=OptionValueKind.PROJECTIVE_FACE,
                        help=f"projective defect {kind} N,CUT,WIDTH,ROW0,ROW1,FREE,FIXED,SECTOR",
                    ),
                )
                for name, kind in (
                    ("continued_fraction_defect", "parity"),
                    ("continued_fraction_exact_count", "count"),
                )
            ),
            (
                "continued_fraction_complete_rows",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    help="number of complete unpadded rows starting at 5^1 for an ordered product or covector",
                ),
            ),
            (
                "continued_fraction_covector",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.INTEGER_VECTOR,
                    help="homogeneous form c0,...,cd in ascending powers of X, modulo 5^k",
                ),
            ),
            (
                "continued_fraction_polynomial",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.INTEGER_VECTOR,
                    help="exclude a fixed integer polynomial c0,...,cd on the complete real CF",
                ),
            ),
            (
                "continued_fraction_rotor",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    value_kind=OptionValueKind.ROTOR_VECTOR,
                    help="reference phase R,Q and inner CUT,WIDTH,ROWS for a fixed temporal band",
                ),
            ),
            (
                "continued_fraction_max_coefficients",
                OptionSpec(
                    None,
                    (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
                    help="coefficient limit 1..100000 (cylinder default 20000, polynomial default 4096)",
                ),
            ),
            (
                "max_observer_terms",
                OptionSpec(
                    1_000_000,
                    (
                        ObservationId.ARITHMETIC_RAW_SUFFIX,
                        ObservationId.SAFETY_SEED_EXCLUSION,
                        ObservationId.SAFETY_SEED_COUNT,
                        ObservationId.SAFETY_SEED_RANGE,
                        ObservationId.TEMPORAL_SPACETIME,
                        ObservationId.TEMPORAL_DIAGONAL_CARRY,
                        ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                    ),
                ),
            ),
        ),
        bounded_observations=(ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
        matrix=MatrixCapability(
            "number_compiler.api.matrix_observation",
            "antihydra_transfer",
            MatrixCoordinate.CENTER_SPLIT,
            32,
            256,
            default_coordinate=None,
            law=MatrixLaw.AFFINE_PREFIX_SAFETY,
        ),
    )
