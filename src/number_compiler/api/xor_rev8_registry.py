"""Metadata for the two OCTAL XOR recurrence entry points."""

from number_compiler.api.cli_types import XorRev8ObservationOptions
from number_compiler.api.family_types import (
    AdapterBinding,
    FamilyCapability,
    FamilySpec,
    ObservationValueBinding,
)
from number_compiler.api.observation_types import (
    IndexUnit,
    ObservationAdapterBinding,
    ObservationId,
    OptionSpec,
)
from number_compiler.api.query_types import Xor2Rev8TermQuery, Xor3Rev8TermQuery


def xor_rev8_spec(
    query: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
) -> FamilySpec:
    band = ObservationId.SPATIAL_DIGIT_BAND
    return FamilySpec(
        FamilyCapability(
            IndexUnit.ITERATIONS, ("seed",), (band, ObservationId.METRICS)
        ),
        query,
        AdapterBinding("number_compiler.api.projections.xor_rev8", "project"),
        ObservationAdapterBinding(
            "number_compiler.api.xor_rev8_observation",
            "prepare_noop",
            "admit",
            "observe",
        ),
        term_observation=ObservationValueBinding(
            XorRev8ObservationOptions, ("spatial_band_start", "spatial_band_count")
        ),
        observer_options=(
            (
                "spatial_band_start",
                OptionSpec(
                    0,
                    (band,),
                    name="spatial_band_start",
                    help="first units-first octal digit coordinate",
                ),
            ),
            (
                "spatial_band_count",
                OptionSpec(
                    1,
                    (band,),
                    name="spatial_band_count",
                    help="number of octal digits to return (1 to 4096)",
                ),
            ),
        ),
    )
