"""Canonical common continued-fraction observation options."""

from number_compiler.api.observation_types import ObservationId, OptionSpec

CONTINUED_FRACTION_MAX_COEFFICIENTS = (
    "continued_fraction_max_coefficients",
    OptionSpec(
        None,
        (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
        help="maximum charged continued-fraction coefficients",
    ),
)
