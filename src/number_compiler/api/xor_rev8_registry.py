"""Metadata for the two OCTAL XOR recurrence entry points."""

from dataclasses import replace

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
    OptionSpec,
    OptionValueKind,
)
from number_compiler.api.query_types import Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.api.radix_seed_options import marked_seed_option


def xor_rev8_spec(
    query: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
) -> FamilySpec:
    band = ObservationId.SPATIAL_DIGIT_BAND
    hermite = ObservationId.SPATIAL_HERMITE
    options = tuple(
        (name, replace(option, information=(band, hermite)))
        for name, option in SPATIAL_BAND_OPTIONS
    )
    return FamilySpec(
        FamilyCapability(
            IndexUnit.ITERATIONS, ("seed",), (band, hermite, ObservationId.METRICS)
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
            XorRev8ObservationOptions, SPATIAL_BAND_FIELDS
        ),
        observer_options=options
        + (
            (
                "xor_real_band_start",
                OptionSpec(None, (), help="first fixed-marker octal exponent"),
            ),
            (
                "xor_real_band_count",
                OptionSpec(None, (), help="number of fixed-marker octal digits"),
            ),
            (
                "xor_tail_limit",
                OptionSpec(128, (), help="maximum lower-tail refinement digits"),
            ),
            marked_seed_option("integer or exact source for a labelled finite XOR cut"),
            (
                "xor_cut_places",
                OptionSpec(
                    None, (), help="octal fractional places for a finite source cut"
                ),
            ),
            (
                "xor_max_cut_work",
                OptionSpec(1_000_000, (), help="maximum source cutoff work"),
            ),
            (
                "xor_allow_ambiguous",
                OptionSpec(
                    False,
                    (),
                    value_kind=OptionValueKind.BOOLEAN,
                    help="retain both carry sides in a finite cutoff diagnostic",
                ),
            ),
        ),
    )
