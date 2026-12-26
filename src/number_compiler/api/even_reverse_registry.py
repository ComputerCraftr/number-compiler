"""Registry declarations for bounded ordinary even-radix reversal."""

from dataclasses import replace

from number_compiler.api.cli_types import InformationOptions
from number_compiler.api.family_types import (
    SPATIAL_BAND_OPTIONS,
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
    ObservationValueBinding,
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
)
from number_compiler.api.query_types import (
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
            FamilyCapability(IndexUnit.ITERATIONS, ("seed",), (ObservationId.METRICS,)),
            query,
            AdapterBinding("number_compiler.api.projections.even_reverse", "project"),
            ObservationAdapterBinding(
                "number_compiler.api.observation_adapters",
                "prepare_noop",
                "admit_noop",
                "observe_noop",
            ),
            term_observation=ObservationValueBinding(InformationOptions),
            observer_options=(
                *RADIX_WORK_OPTIONS,
                *(
                    (name, replace(option, information=()))
                    for name, option in SPATIAL_BAND_OPTIONS
                ),
                MULTIPLY_SEED,
            ),
        )

    return (
        make(TwoReverseSixTermQuery),
        make(ThreeReverseSixTermQuery),
        make(TwoReverseFourteenTermQuery),
    )
