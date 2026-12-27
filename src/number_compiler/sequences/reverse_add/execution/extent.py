"""Lazy exact width descriptors owned by the reverse/add family."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from math import ceil, log2

from number_compiler.arithmetic.fields.radix import (
    bit_width,
    digits_lsd,
    value_from_lsd_digits,
)
from number_compiler.arithmetic.fields.radix_scale import bounded_radix_value
from number_compiler.arithmetic.fields.symbolic_extent import (
    CoordinatePresentation,
    integer_text,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.output_stream_metrics import closing_output_stream


def output_bits_bound(width: int, base: int) -> int:
    """Presentation estimate for a canonical word, independent of its leading digit."""
    return width if base == 2 else max(1, ceil(width * log2(base)))


def read_reverse_value(
    width: int, base: int, max_bits: int, stream: Callable[[], Iterator[int]]
) -> int:
    """Refuse impossible widths before opening the source, then resolve tight caps."""
    if width > 1 and (width - 1) * (base.bit_length() - 1) >= max_bits:
        raise BudgetExhausted("reverse-add value exceeds the bit cap")
    with closing_output_stream(stream()) as digits:
        # Presentation estimates use floating logarithms. Even a one-digit
        # base just above a power of two can round down to the cap.
        if width * (base - 1).bit_length() > max_bits:
            return bounded_radix_value(digits, base, max_bits)
        return value_from_lsd_digits(digits, base)


def _normalize(obj: ReverseAddExtent | ReverseAddBitExtent) -> None:
    seed, base, generation = int(obj.seed), int(obj.base), int(obj.generation)
    if seed < 0 or base < 2 or generation < 0:
        raise ValueError((seed, base, generation))
    object.__setattr__(obj, "seed", seed)
    object.__setattr__(obj, "base", base)
    object.__setattr__(obj, "generation", generation)


def _coordinate(generation: int, value: CoordinatePresentation | None) -> str:
    if value is not None and generation == value[0]:
        return value[1]
    return integer_text(generation)


@dataclass(frozen=True, slots=True)
class ReverseAddExtent:
    """Exact lazy radix width of one reverse/add term."""

    seed: int
    base: int
    generation: int

    def __post_init__(self) -> None:
        _normalize(self)

    @property
    def canonical_key(self) -> tuple[object, ...]:
        return ("reverse-add-extent", self.seed, self.base, self.generation)

    @property
    def description_bits(self) -> int:
        return (
            bit_width(self.seed) + bit_width(self.base) + bit_width(self.generation) + 3
        )

    @property
    def maximum(self) -> int:
        return len(digits_lsd(self.seed, self.base)) + self.generation

    def materialize(self) -> int:
        from number_compiler.sequences.reverse_add.execution.power import (
            ReverseAddPoweredTerm,
        )

        return ReverseAddPoweredTerm(self.seed, self.generation, base=self.base).width()

    def contains_index(self, position: int) -> bool:
        position = int(position)
        return 0 <= position < self.maximum and position < self.materialize()

    def __lt__(self, other: object) -> bool:
        if isinstance(other, int):
            return self.materialize() < other
        return NotImplemented

    def __le__(self, other: object) -> bool:
        if isinstance(other, int):
            return self.materialize() <= other
        return NotImplemented

    def __gt__(self, other: object) -> bool:
        if isinstance(other, int):
            return self.materialize() > other
        return NotImplemented

    def __ge__(self, other: object) -> bool:
        if isinstance(other, int):
            return self.materialize() >= other
        return NotImplemented

    def to_json_value(
        self, coordinate: CoordinatePresentation | None = None
    ) -> dict[str, object]:
        generation = (
            coordinate[2]
            if coordinate is not None and self.generation == coordinate[0]
            else self.generation
        )
        return {
            "kind": "reverse-add-extent",
            "seed": self.seed,
            "base": self.base,
            "generation": generation,
            "expression": f"width(reverse_add(seed={integer_text(self.seed)},base={integer_text(self.base)})[{_coordinate(self.generation, coordinate)}])",
        }

    def __repr__(self) -> str:
        return str(self.to_json_value()["expression"])


@dataclass(frozen=True, slots=True)
class ReverseAddBitExtent:
    """Exact lazy upper bit extent implied by the radix width."""

    seed: int
    base: int
    generation: int

    def __post_init__(self) -> None:
        _normalize(self)

    @property
    def canonical_key(self) -> tuple[object, ...]:
        return ("reverse-add-bit-extent", self.seed, self.base, self.generation)

    @property
    def description_bits(self) -> int:
        return (
            bit_width(self.seed) + bit_width(self.base) + bit_width(self.generation) + 4
        )

    def materialize(self) -> int:
        width = ReverseAddExtent(self.seed, self.base, self.generation).materialize()
        return output_bits_bound(width, self.base)

    def _compare_int(self, other: int) -> int:
        value = self.materialize()
        other = int(other)
        return (value > other) - (value < other)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, ReverseAddBitExtent):
            return (self.seed, self.base, self.generation) == (
                other.seed,
                other.base,
                other.generation,
            )
        if isinstance(other, int):
            return self._compare_int(other) == 0
        return False

    def __lt__(self, other: object) -> bool:
        if isinstance(other, int):
            return self._compare_int(other) < 0
        return NotImplemented

    def __le__(self, other: object) -> bool:
        if isinstance(other, int):
            return self._compare_int(other) <= 0
        return NotImplemented

    def __gt__(self, other: object) -> bool:
        if isinstance(other, int):
            return self._compare_int(other) > 0
        return NotImplemented

    def __ge__(self, other: object) -> bool:
        if isinstance(other, int):
            return self._compare_int(other) >= 0
        return NotImplemented

    def to_json_value(
        self, coordinate: CoordinatePresentation | None = None
    ) -> dict[str, object]:
        generation = (
            coordinate[2]
            if coordinate is not None and self.generation == coordinate[0]
            else self.generation
        )
        return {
            "kind": "reverse-add-bit-extent",
            "seed": self.seed,
            "base": self.base,
            "generation": generation,
            "expression": f"bit_extent(reverse_add(seed={integer_text(self.seed)},base={integer_text(self.base)})[{_coordinate(self.generation, coordinate)}])",
        }

    def __repr__(self) -> str:
        return str(self.to_json_value()["expression"])


__all__ = ["ReverseAddBitExtent", "ReverseAddExtent"]
