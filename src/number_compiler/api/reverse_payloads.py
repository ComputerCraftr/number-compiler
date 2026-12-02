"""Payload adapters for decimal reverse recurrences."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING, Generic, Protocol, TypeVar

from number_compiler.arithmetic.contracts.exact_tree_context import source_reads_only
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.symbolic_extent import Extent
from number_compiler.sequences.reverse_add.execution.extent import ReverseAddBitExtent

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
    from number_compiler.sequences.five_reverse.term import FiveReverseTerm
    from number_compiler.sequences.reverse_add.execution.power import (
        ReverseAddPoweredTerm,
    )
    from number_compiler.sequences.reverse_add.execution.power_metrics import (
        ReverseAddPowerMetrics,
    )
    from number_compiler.sequences.xor_rev8.term import XorRev8Term


@dataclass(frozen=True, slots=True)
class PoweredReverseAddTermPayload:
    term: ReverseAddPoweredTerm

    def __post_init__(self) -> None:
        from number_compiler.sequences.reverse_add.execution.power import (
            ReverseAddPoweredTerm,
        )

        if type(self.term) is not ReverseAddPoweredTerm:
            raise TypeError("powered reverse payload requires its exact term type")

    @property
    def estimated_bit_length(self) -> Extent:
        # Keep the exact bit cap lazy for the same reason as the exact radix
        # width: construction itself must not execute the endpoint transducer.
        return ReverseAddBitExtent(self.term.seed, self.term.base, self.term.generation)

    def digits(self) -> tuple[int, ...]:
        return self.term.digits()

    def iter_digits(self, *, reverse: bool = False) -> Iterator[int]:
        if type(reverse) is not bool:
            raise TypeError("reverse must be a Boolean")
        if not reverse:
            return self.term.iter_digits()
        # Text emission is already linear in the digit count.  Reversing the
        # final stream here does not pollute pre-print construction/projection.
        return iter(reversed(self.term.digits()))

    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if index < 0:
            raise IndexError(index)
        self.term.prepare_recursive_source_authority()
        return self._digit_source_only(index)

    @source_reads_only
    def _digit_source_only(self, index: int) -> int:
        return self.term.digit(index)

    def materialize(self, *, max_bits: int) -> int:
        return self.term.materialize(max_bits=max_bits)

    def power_metrics(self) -> ReverseAddPowerMetrics:
        return self.term.metrics()


class _DecimalReversalOwner(Protocol):
    @property
    def maximum_width(self) -> int: ...

    def iter_digits(self) -> Iterator[int]: ...

    def digit(self, index: int, /) -> int: ...

    def materialize(self, *, max_bits: int) -> int: ...


_ReversalOwner = TypeVar("_ReversalOwner", bound=_DecimalReversalOwner)


@dataclass(frozen=True, slots=True)
class XorRev8TermPayload:
    term: XorRev8Term

    @property
    def estimated_bit_length(self) -> int:
        return self.term.estimated_bit_length

    def materialize(self, *, max_bits: int) -> int:
        return self.term.materialize(max_bits=max_bits)

    def digit(self, index: int) -> int:
        return self.term.read_digit_band(index, 1)[0]

    def digits(self) -> tuple[int, ...]:
        from number_compiler.arithmetic.fields.radix import digits_lsd

        return digits_lsd(self.materialize(max_bits=self.term.query.max_state_bits), 8)


@dataclass(frozen=True, slots=True)
class _DecimalReversalPayload(Generic[_ReversalOwner]):
    """Common demanded output; concrete subclasses authenticate their owner."""

    term: _ReversalOwner

    @property
    def estimated_bit_length(self) -> int:
        return 4 * self.term.maximum_width

    def digits(self) -> tuple[int, ...]:
        return tuple(self.term.iter_digits())

    def iter_digits(self) -> Iterator[int]:
        return self.term.iter_digits()

    def digit(self, index: int) -> int:
        return self.term.digit(index)

    def materialize(self, *, max_bits: int) -> int:
        return self.term.materialize(max_bits=max_bits)


@dataclass(frozen=True, slots=True)
class DoubleReverseTermPayload(_DecimalReversalPayload["DoubleReverseTerm"]):
    """Demand adapter for the fixed decimal U(n)=2*reverse(n) recurrence."""

    term: DoubleReverseTerm

    def __post_init__(self) -> None:
        from number_compiler.sequences.double_reverse.power import DoubleReverseTerm

        if type(self.term) is not DoubleReverseTerm:
            raise TypeError("double-reverse payload requires its exact term type")


@dataclass(frozen=True, slots=True)
class FiveReverseTermPayload(_DecimalReversalPayload["FiveReverseTerm"]):
    """Demand adapter for the bounded five-times-decimal-reversal owner."""

    term: FiveReverseTerm

    def __post_init__(self) -> None:
        from number_compiler.sequences.five_reverse.term import FiveReverseTerm

        if type(self.term) is not FiveReverseTerm:
            raise TypeError("five-reverse payload requires its exact term type")
