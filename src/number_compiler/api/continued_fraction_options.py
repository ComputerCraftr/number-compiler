"""Canonical common continued-fraction observation options."""

from number_compiler.api.observation_types import (
    ObservationId,
    OptionSpec,
    OptionValueKind,
)

CONTINUED_FRACTION_MAX_COEFFICIENTS = (
    "continued_fraction_max_coefficients",
    OptionSpec(
        None,
        (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
        help="maximum charged continued-fraction coefficients",
    ),
)

PHYSICAL_CF_OPTIONS = (
    CONTINUED_FRACTION_MAX_COEFFICIENTS,
    (
        "continued_fraction_cut_mode",
        OptionSpec(
            None,
            (ObservationId.ARITHMETIC_CONTINUED_FRACTION,),
            value_kind=OptionValueKind.CHOICE,
            choices=("finite", "marked"),
            help="fix both fractional widths for rational (finite) or certified real (marked) cuts",
        ),
    ),
    *(
        (
            name,
            OptionSpec(
                default, (ObservationId.ARITHMETIC_CONTINUED_FRACTION,), help=help_text
            ),
        )
        for name, default, help_text in (
            (
                "continued_fraction_source_digits",
                None,
                "source digits for the finite CF bracket",
            ),
            (
                "continued_fraction_coefficients",
                None,
                "number of guarded CF coefficients",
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
)
