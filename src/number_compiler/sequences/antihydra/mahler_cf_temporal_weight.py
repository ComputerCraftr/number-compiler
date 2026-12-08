"""Source-bound weighted prefix of a settled five-column CF action."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Self, TypeAlias, cast

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    multiply_entries,
)
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.sequences.antihydra.mahler_cf_low_period import settled_interval

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )

_MODULUS = 25
_IDENTITY: MatrixEntries = (1, 0, 0, 1)
_ZERO: MatrixEntries = (0, 0, 0, 0)
_ONE_POLYNOMIAL = (1, 0, 0, 0)
_ZERO_SUM = (_ZERO, _ZERO, _ZERO, _ZERO)
_MAX_COORDINATE_BITS = 4096
_ISSUER = object()

Polynomial: TypeAlias = tuple[int, int, int, int]
WeightedMatrices: TypeAlias = tuple[
    MatrixEntries, MatrixEntries, MatrixEntries, MatrixEntries
]
WeightedTransfer: TypeAlias = tuple[MatrixEntries, Polynomial, WeightedMatrices]

_EMPTY: WeightedTransfer = (_IDENTITY, _ONE_POLYNOMIAL, _ZERO_SUM)


def _multiply(left: MatrixEntries, right: MatrixEntries) -> MatrixEntries:
    return cast(
        MatrixEntries,
        tuple(value % _MODULUS for value in multiply_entries(left, right)),
    )


def _compose(first: WeightedTransfer, second: WeightedTransfer) -> WeightedTransfer:
    """Join P, U, S as PP', UU', S + U P S' in chronological order."""
    product, weight, total = first
    following_product, following_weight, following_total = second
    next_weight = tuple(
        sum(
            weight[index] * following_weight[degree - index]
            for index in range(degree + 1)
        )
        % _MODULUS
        for degree in range(4)
    )
    transported = tuple(
        _multiply(product, coefficient) for coefficient in following_total
    )
    next_total = tuple(
        cast(
            MatrixEntries,
            tuple(
                (
                    total[degree][entry]
                    + sum(
                        weight[index] * transported[degree - index][entry]
                        for index in range(degree + 1)
                    )
                )
                % _MODULUS
                for entry in range(4)
            ),
        )
        for degree in range(4)
    )
    return (
        _multiply(product, following_product),
        cast(Polynomial, next_weight),
        cast(WeightedMatrices, next_total),
    )


@dataclass(frozen=True, slots=True)
class WeightedPrefix:
    """Exact endpoint and coefficients of the ordered weighted prefix."""

    endpoint: MatrixEntries
    coefficients: WeightedMatrices
    joins: int


@dataclass(frozen=True, slots=True, init=False)
class Pow5TemporalWeightedAction:
    """A reusable cut-five action bound to one physical source and epoch."""

    _block: Pow5OrderedBlock
    _start: int
    _prefixes: tuple[WeightedTransfer, ...]
    _issue_joins: int
    _reservation: LedgerReservation
    _binding: tuple[object, ...]
    _issuer: object
    _closed: bool = False

    def __init__(self) -> None:
        raise TypeError("weighted temporal actions require an authenticated source")

    def __enter__(self) -> Self:
        self._authenticate()
        return self

    def __exit__(self, *_args: object) -> None:
        self.close()

    def close(self) -> None:
        if not self._closed:
            object.__setattr__(self, "_closed", True)
            self._reservation.close()

    def _authenticate(self) -> Pow5OrderedBlockSource:
        if self._issuer is not _ISSUER or self._closed:
            raise ValueError("weighted temporal action is closed or foreign")
        source, epoch = self._block.context_source()
        source.ledger.validate_reservation(self._reservation)
        if source.checked_temporal_start(
            self._block, epoch
        ) != self._start or self._binding != (
            self._block,
            source,
            epoch,
            self._start,
            self._prefixes,
            self._issue_joins,
            self._reservation,
        ):
            raise ValueError("weighted temporal source binding changed")
        source.ledger.check_capacity()
        return source

    @property
    def acquisition_work(self) -> tuple[int, int]:
        """Return the issued physical row actions and their composition count."""
        self._authenticate()
        return 8, self._issue_joins

    def prefix(self, rows: int) -> WeightedPrefix:
        """Sum (1+X)^i times each preceding ordered row product mod X^4."""
        require_integer(rows, "weighted temporal rows", 0)
        if rows.bit_length() > _MAX_COORDINATE_BITS:
            raise ValueError("weighted temporal rows exceed the coordinate budget")
        self._authenticate()
        with self._block.context_reservation() as scratch:
            scratch.reserve(nodes=512 + 2 * ((rows.bit_length() + 63) // 64))
            # The issued transfer has checked that 750 physical returns clear
            # the endpoint, the shift polynomial and every weighted term.
            retained_rows = rows % (8 * 750)
            copies, tail = divmod(retained_rows, 8)
            powered = binary_power(
                self._prefixes[8], copies, identity=_EMPTY, compose=_compose
            )
            result = powered.value
            joins = powered.compositions
            if tail:
                result = _compose(result, self._prefixes[tail])
                joins += 1
            self._authenticate()
            return WeightedPrefix(result[0], result[2], joins)


def issue_temporal_weighted_action(
    block: Pow5OrderedBlock,
) -> Pow5TemporalWeightedAction:
    """Check and retain the source's eight ordered five-digit row actions."""
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
    )

    if type(block) is not Pow5OrderedBlock:
        raise TypeError("weighted temporal action requires an issued ordered block")
    source, epoch = block.context_source()
    start = source.checked_temporal_start(block, epoch)
    reservation = block.context_reservation()
    try:
        reservation.reserve(entries=1, nodes=1024)
        # For n >= 5, the five-digit residue is 5**5 times 5**(n-5)
        # modulo 2**5, and 5**8 == 1 modulo 2**5. Thus these eight
        # source-bound physical rows repeat at the same width and phase.
        prefixes = [_EMPTY]
        for offset in range(8):
            row = cast(
                MatrixEntries,
                tuple(
                    value % _MODULUS for value in settled_interval(start + offset, 5, 0)
                ),
            )
            row_transfer: WeightedTransfer = (
                row,
                (1, 1, 0, 0),
                (_IDENTITY, _ZERO, _ZERO, _ZERO),
            )
            prefixes.append(_compose(prefixes[-1], row_transfer))
        closure = binary_power(prefixes[-1], 750, identity=_EMPTY, compose=_compose)
        if closure.value != _EMPTY:
            raise ArithmeticError(
                "weighted temporal return failed its complete closure"
            )
        retained = tuple(prefixes)
        issue_joins = 8 + closure.compositions
        result = object.__new__(Pow5TemporalWeightedAction)
        binding = (block, source, epoch, start, retained, issue_joins, reservation)
        for name, value in (
            ("_block", block),
            ("_start", start),
            ("_prefixes", retained),
            ("_issue_joins", issue_joins),
            ("_reservation", reservation),
            ("_binding", binding),
            ("_issuer", _ISSUER),
            ("_closed", False),
        ):
            object.__setattr__(result, name, value)
        return result
    except BaseException:
        reservation.close()
        raise
