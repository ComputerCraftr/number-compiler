"""Seed and band options shared by the radix-marked reversal families."""

from number_compiler.api.observation_types import OptionSpec, OptionValueKind
from number_compiler.arithmetic.contracts.backward_source import BackwardSource

BACKWARD_SOURCE_OPTION = (
    "backward_source",
    OptionSpec(
        None,
        (),
        value_kind=OptionValueKind.CHOICE,
        choices=tuple(mode.value for mode in BackwardSource),
        help=(
            "periodic inverse residue or binary approximation (1 < seed < 2): "
            "complement_reflected ticks 0..2; zero_padded ticks 0..3"
        ),
    ),
)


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
RADIX_WORK_OPTIONS = (
    ("max_radix_work", OptionSpec(None, (), help="maximum exact root window work")),
)
