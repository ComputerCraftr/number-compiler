"""Registry declarations for bounded ordinary even-radix reversal."""

from number_compiler.api.cli_types import InformationOptions
from number_compiler.api.continued_fraction_options import PHYSICAL_CF_OPTIONS
from number_compiler.api.family_types import (
    MARKED_BAND_OPTIONS,
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
    ObservationValueBinding,
    SizeBound,
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
)
from number_compiler.api.query_types import (
    CoprimeReverseCutQuery,
    ThreeReverseSixTermQuery,
    TwoReverseFourteenTermQuery,
    TwoReverseSixTermQuery,
)
from number_compiler.api.radix_seed_options import MULTIPLY_SEED, RADIX_WORK_OPTIONS


def specs() -> tuple[FamilySpec, FamilySpec, FamilySpec]:
    """Use the same typed projection and shared metrics contract for each radix."""

    def make(
        query: type[TwoReverseSixTermQuery]
        | type[ThreeReverseSixTermQuery]
        | type[TwoReverseFourteenTermQuery],
    ) -> FamilySpec:
        return FamilySpec(
            FamilyCapability(
                IndexUnit.ITERATIONS,
                ("seed",),
                (
                    ObservationId.METRICS,
                    ObservationId.ARITHMETIC_CONTINUED_FRACTION,
                ),
            ),
            query,
            AdapterBinding("number_compiler.api.projections.even_reverse", "project"),
            ObservationAdapterBinding(
                "number_compiler.api.observation_adapters",
                "prepare_noop",
                "admit_noop",
                "observe_noop",
            ),
            output_bound=SizeBound.MULTIPLY_REVERSE,
            term_observation=ObservationValueBinding(InformationOptions),
            observer_options=(
                *PHYSICAL_CF_OPTIONS,
                *RADIX_WORK_OPTIONS,
                *MARKED_BAND_OPTIONS,
                MULTIPLY_SEED,
            ),
        )

    return (
        make(TwoReverseSixTermQuery),
        make(ThreeReverseSixTermQuery),
        make(TwoReverseFourteenTermQuery),
    )


def coprime_cut_spec() -> FamilySpec:
    """Register one finite source-cut capability, not arbitrary scalar terms."""
    return FamilySpec(
        FamilyCapability(
            IndexUnit.ITERATIONS,
            ("seed", "radix", "multiplier"),
            (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
        ),
        CoprimeReverseCutQuery,
        AdapterBinding("number_compiler.api.projections.coprime_cut", "project"),
        ObservationAdapterBinding(
            "number_compiler.api.observation_adapters",
            "prepare_noop",
            "admit_noop",
            "observe_noop",
        ),
        description="Finite two-tick rational or certified real cuts only. Marked mode also accepts pi, e and phi.",
        supports_scalar_terms=False,
        term_observation=ObservationValueBinding(InformationOptions),
        observer_options=(*PHYSICAL_CF_OPTIONS, MULTIPLY_SEED),
    )
