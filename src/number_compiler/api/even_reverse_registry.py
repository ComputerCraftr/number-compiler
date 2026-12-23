"""Registry declarations for bounded ordinary even-radix reversal."""

from number_compiler.api.family_types import (
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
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
        )

    return (
        make(TwoReverseSixTermQuery),
        make(ThreeReverseSixTermQuery),
        make(TwoReverseFourteenTermQuery),
    )
