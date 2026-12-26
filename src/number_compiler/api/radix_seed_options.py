"""Seed and band options shared by the radix-marked reversal families."""

import argparse

from number_compiler.api.observation_types import OptionSpec, OptionValueKind


def marked_seed_option(help_text: str) -> tuple[str, OptionSpec]:
    return (
        "seed",
        OptionSpec(
            None, (), value_kind=OptionValueKind.RADIX_MARKED_SEED, help=help_text
        ),
    )


MULTIPLY_SEED = marked_seed_option(
    "integer, exact decimal, P/Q, sqrt(P/Q), or root(degree,P/Q). Fractional and root seeds require even --nth"
)
ROOT_BAND_OPTIONS = (
    (
        "root_band_start",
        OptionSpec(None, (), help=argparse.SUPPRESS),
    ),
    ("root_band_count", OptionSpec(None, (), help=argparse.SUPPRESS)),
    ("max_radix_work", OptionSpec(None, (), help="maximum exact root window work")),
)
