"""Fixed OEIS command sources and coordinate projections for the CLI."""

from __future__ import annotations

from dataclasses import dataclass
from enum import StrEnum
from types import MappingProxyType
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.family_identity import FamilyId

if TYPE_CHECKING:
    from number_compiler.api.cli_types import PresentationOptions, QueryRequest
    from number_compiler.api.output_schema import IndexValue


class OEISProjection(StrEnum):
    TERM = "term"
    PRIME_COUNT = "prime_count"
    COLLATZ_FIRST_ONE = "collatz_first_one"
    POW5_DIGITS = "pow5_digits"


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


@dataclass(frozen=True, slots=True)
class OEISRequest:
    """An OEIS coordinate and its admitted native request, when applicable."""

    command: OEISCommand
    index: int
    presentation: PresentationOptions
    native: QueryRequest | None
    metrics_requested: bool = False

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
)

OEIS_COMMANDS = MappingProxyType({command.identifier: command for command in _COMMANDS})


def oeis_command(name: str) -> OEISCommand | None:
    """Find a command by case-insensitive identifier."""
    return OEIS_COMMANDS.get(name.lower())
