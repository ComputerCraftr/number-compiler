"""Metadata for the two OCTAL XOR recurrence entry points."""

from number_compiler.api.cli_types import XorRev8ObservationOptions
from number_compiler.api.family_types import (
    SPATIAL_BAND_FIELDS,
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
            "number_compiler.api.spatial_band_observation",
            "prepare_noop",
            "admit",
            "observe",
        ),
        term_observation=ObservationValueBinding(
            XorRev8ObservationOptions, SPATIAL_BAND_FIELDS
        ),
        observer_options=SPATIAL_BAND_OPTIONS,
    )
