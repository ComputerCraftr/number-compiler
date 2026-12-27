"""Fixed OEIS command sources and coordinate projections for the CLI."""

from __future__ import annotations

from dataclasses import dataclass
from enum import StrEnum
from types import MappingProxyType
from typing import TYPE_CHECKING

from number_compiler.api.observation_types import IndexUnit, OutputFormat
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from number_compiler.api.cli_types import PresentationOptions, QueryRequest
    from number_compiler.api.output_schema import IndexValue


class OEISProjection(StrEnum):
    TERM = "term"
    PRIME_COUNT = "prime_count"
    COLLATZ_FIRST_ONE = "collatz_first_one"
    POW5_DIGITS = "pow5_digits"
    COMMA_BRANCH = "comma_branch"


@dataclass(frozen=True, slots=True)
class OEISCommand:
    """One public index mapped to an existing source and exact projection."""

    identifier: str
    family: FamilyId
    offset: int
    index_shift: int
    divisor: int
    fixed_options: tuple[tuple[str, int], ...]
    description: str
    value_at_zero: int | None = None
    projection: OEISProjection = OEISProjection.TERM
    legacy_family_options: bool = False
    aliases: tuple[str, ...] = ()
    index_unit: IndexUnit = IndexUnit.OEIS_INDEX
    allowed_info: tuple[str, ...] = ("metrics",)
    supports_no_value: bool = False
    comma_limits: bool = False


@dataclass(frozen=True, slots=True)
class OEISRequest:
    """An OEIS coordinate and its admitted native request, when applicable."""

    command: OEISCommand
    index: int
    presentation: PresentationOptions
    native: QueryRequest | None
    metrics_requested: bool = False
    public_name: str | None = None
    certificate_requested: bool = False
    max_comma_states: int = 131_072
    max_comma_work: int = 1_000_000

    def __post_init__(self) -> None:
        """Direct projections have their own units, independent of term caps."""
        if (
            self.presentation.no_value
            or self.presentation.format is OutputFormat.SYMBOLIC
        ):
            return
        projection = self.command.projection
        limit = self.presentation.max_output_bits
        if projection is OEISProjection.POW5_DIGITS:
            # 5^n >= 4^n, including n=0.
            exceeds = 2 * self.index + 1 > limit
        elif projection is OEISProjection.COLLATZ_FIRST_ONE:
            # Even an uninterrupted run of halvings needs ceil(log2(seed)) ticks.
            exceeds = (self.index - 1).bit_length().bit_length() > limit
        elif projection is OEISProjection.PRIME_COUNT:
            # The primes 2 and 3 already require two bits in the count.
            exceeds = self.index >= 3 and limit < 2
        else:
            return
        if exceeds:
            raise BudgetExhausted(f"output exceeds --max-output-bits ({limit})")

    @property
    def presentation_index(self) -> IndexValue:
        return self.presentation.index.value(self.index)


_COMMANDS = (
    OEISCommand(
        "a000040",
        FamilyId.PRIME,
        1,
        -1,
        1,
        (("start", 2),),
        "One-based prime rank, starting at 2.",
    ),
    OEISCommand(
        "a000215",
        FamilyId.FERMAT,
        0,
        0,
        1,
        (),
        "Fermat numbers by index, starting with 3.",
    ),
    OEISCommand(
        "a000225",
        FamilyId.MERSENNE,
        0,
        0,
        1,
        (),
        "Mersenne numbers by exponent, including 2^0 - 1 = 0.",
        value_at_zero=0,
    ),
    OEISCommand(
        "a000351",
        FamilyId.ANTIHYDRA,
        0,
        0,
        1,
        (),
        "Powers of five by exponent, including 5^0 = 1.",
        projection=OEISProjection.POW5_DIGITS,
    ),
    OEISCommand(
        "a000720",
        FamilyId.PRIME,
        1,
        0,
        1,
        (("start", 2),),
        "Number of primes less than or equal to the index.",
        projection=OEISProjection.PRIME_COUNT,
    ),
    OEISCommand(
        "a006577",
        FamilyId.COLLATZ,
        1,
        0,
        1,
        (),
        "Ordinary Collatz ticks to the first 1, with the index as the seed.",
        projection=OEISProjection.COLLATZ_FIRST_ONE,
    ),
    OEISCommand(
        "a006960",
        FamilyId.REVERSE_ADD,
        0,
        0,
        1,
        (("seed", 196), ("base", 10)),
        "Decimal reverse/add from 196, including the seed at index 0.",
    ),
    OEISCommand(
        "a008884",
        FamilyId.COLLATZ,
        0,
        0,
        1,
        (("seed", 27), ("radix", 2)),
        "Physical Collatz trajectory from 27, continuing through 1, 4, 2.",
    ),
    OEISCommand(
        "a036447",
        FamilyId.DOUBLE_REVERSE,
        0,
        1,
        2,
        (("seed", 1),),
        "Double then reverse decimal digits, starting from 1.",
    ),
    OEISCommand(
        "a045539",
        FamilyId.FIVE_REVERSE,
        0,
        1,
        5,
        (("seed", 1),),
        "Multiply by five then reverse decimal digits, starting from 1.",
    ),
    OEISCommand(
        "a367620",
        FamilyId.A367620,
        1,
        0,
        1,
        (),
        "One-based Comma sequence, starting from 20.",
        legacy_family_options=True,
        aliases=("comma",),
    ),
    OEISCommand(
        "a386792",
        FamilyId.ANTIHYDRA,
        0,
        0,
        1,
        (),
        "Antihydra arithmetic state from 8, indexed by arithmetic returns.",
    ),
    OEISCommand(
        "a400003",
        FamilyId.A367620,
        1,
        0,
        1,
        (),
        "One-based smaller/larger fork choices on the source-20 safe path.",
        projection=OEISProjection.COMMA_BRANCH,
        aliases=("comma-branches",),
        index_unit=IndexUnit.COMMA_FORK_INDEX,
        allowed_info=("metrics", "safety.certificate"),
        supports_no_value=True,
        comma_limits=True,
    ),
)

OEIS_COMMANDS = MappingProxyType({command.identifier: command for command in _COMMANDS})


def oeis_command(name: str) -> OEISCommand | None:
    """Find a command by case-insensitive identifier."""
    normalized = name.lower()
    direct = OEIS_COMMANDS.get(normalized)
    if direct is not None:
        return direct
    return next((route for route in _COMMANDS if normalized in route.aliases), None)
