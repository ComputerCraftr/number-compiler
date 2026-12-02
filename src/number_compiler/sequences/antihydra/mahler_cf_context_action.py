"""A source-bound ordered mod-25 action for a fixed receiving context."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Self, cast

from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    multiply_entries,
)
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.resources.metric_keys import antihydra as _keys

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
    )

_IDENTITY: MatrixEntries = (1, 0, 0, 1)
_BASIS: tuple[MatrixEntries, ...] = ((1, 0, 0, -1), (0, 1, 0, 0), (0, 0, 1, 0))
_ISSUER = object()


def _matrix(value: object, name: str) -> MatrixEntries:
    if not is_exact_integer_tuple(value) or len(value) != 4:
        raise ValueError(f"{name} must have four exact integer entries")
    a, b, c, d = value
    return a % 25, b % 25, c % 25, d % 25


def _determinant(matrix: MatrixEntries, modulus: int) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % modulus


def _inverse(matrix: MatrixEntries, modulus: int) -> MatrixEntries:
    a, b, c, d = matrix
    determinant = _determinant(matrix, modulus)
    if determinant % 5 == 0:
        raise ValueError("receiving context is not invertible modulo five")
    inverse = pow(determinant, -1, modulus)
    return cast(
        MatrixEntries, tuple(value * inverse % modulus for value in (d, -b, -c, a))
    )


def _multiply(left: MatrixEntries, right: MatrixEntries, modulus: int) -> MatrixEntries:
    return cast(
        MatrixEntries, tuple(value % modulus for value in multiply_entries(left, right))
    )


@dataclass(frozen=True, slots=True, init=False)
class Pow5ContextAction:
    """A retained 3D adjoint with its actual source block and epoch."""

    _block: Pow5OrderedBlock
    _slices: tuple[tuple[int, int], ...]
    _baseline_context: MatrixEntries
    _product: MatrixEntries
    _columns: tuple[tuple[int, int, int], ...]
    _reservation: LedgerReservation
    _binding: tuple[object, ...]
    _issuer: object
    _closed: bool = False

    def __init__(self) -> None:
        raise TypeError("context actions require an authenticated source")

    def __enter__(self) -> Self:
        self._authenticate()
        return self

    def __exit__(self, *_args: object) -> None:
        self.close()

    def close(self) -> None:
        if not self._closed:
            object.__setattr__(self, "_closed", True)
            self._reservation.close()

    def _authenticate(self) -> None:
        if self._issuer is not _ISSUER:
            raise ValueError("context action has no source authority")
        if self._closed:
            raise ValueError("context action is closed")
        if self._binding != (
            self._block,
            self._block._owner,
            self._block._epoch,
            self._slices,
            self._baseline_context,
            self._product,
            self._columns,
            self._reservation,
        ):
            raise ValueError("context action was altered")
        self._block._owner._authenticate(self._block, self._block._epoch)

    def project(self, context: tuple[int, ...]) -> MatrixEntries:
        """Apply an equal-determinant lift without reading another source row."""
        self._authenticate()
        requested = _matrix(context, "receiving context")
        baseline = self._baseline_context
        if tuple(v % 5 for v in requested) != tuple(v % 5 for v in baseline):
            raise ValueError("receiving context changes its modulo-five phase")
        if _determinant(requested, 25) != _determinant(baseline, 25):
            raise ValueError("receiving context changes its determinant")
        relative = _multiply(requested, _inverse(baseline, 25), 25)
        delta = tuple(
            (value - unit) % 25 for value, unit in zip(relative, _IDENTITY, strict=True)
        )
        if any(value % 5 for value in delta):
            raise ValueError("receiving context is not an admitted lift")
        x, y, z, w = (value // 5 for value in delta)
        if (x + w) % 5:
            raise ValueError("receiving context has a nonzero trace")
        coordinates = (x, y, z)
        image = tuple(
            sum(self._columns[column][row] * coordinates[column] for column in range(3))
            % 5
            for row in range(3)
        )
        a, b, c = image
        jet: MatrixEntries = (1 + 5 * a, 5 * b, 5 * c, 1 - 5 * a)
        result = _multiply(jet, self._product, 25)
        self._block._owner.ledger.bump(_keys.MAHLER_CF_CONTEXT_LIFT_PROJECTIONS)
        return result


def issue_context_action(
    block: Pow5OrderedBlock,
    slices: tuple[tuple[int, int], ...],
    context: tuple[int, ...],
) -> Pow5ContextAction:
    """Issue an ordered context action over source-owned lower intervals."""
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
    )

    if type(block) is not Pow5OrderedBlock:
        raise TypeError("context action requires an issued power-of-five block")
    baseline = _matrix(context, "receiving context")
    _inverse(baseline, 25)
    if type(slices) is not tuple or not 1 <= len(slices) <= 128:
        raise ValueError("context action requires one to 128 ordered intervals")
    count = block.coefficient_count
    end = 0
    total = 0
    for interval in slices:
        if type(interval) is not tuple or len(interval) != 2:
            raise ValueError("context interval must contain start and length")
        start, length = interval
        require_integer(start, "context interval start", end, count)
        require_integer(length, "context interval length", 1, count - start)
        end = start + length
        total += length
    if total > 4096:
        raise ValueError("context action exceeds its coefficient budget")

    ledger = block._owner.ledger
    account = ledger.register(
        f"mahler-cf-context-{ledger.owner_count}", "ordered-cf-context"
    )
    reservation = LedgerReservation(ledger, account)
    try:
        reservation.reserve(entries=1, nodes=64 + 2 * len(slices))
        work = ledger.register(
            f"mahler-cf-context-work-{ledger.owner_count}", "temporary_work"
        )
        with ledger.reservation(work, nodes=64 + 2 * total):
            product = _IDENTITY
            columns = [[0, 0, 0] for _ in range(3)]
            for start, length in slices:
                prefix = cast(MatrixEntries, tuple(entry % 5 for entry in product))
                inverse = _inverse(prefix, 5)
                for index, basis in enumerate(_BASIS):
                    transported = _multiply(_multiply(prefix, basis, 5), inverse, 5)
                    for row, coordinate in enumerate(
                        (transported[0], transported[1], transported[2])
                    ):
                        columns[index][row] = (columns[index][row] + coordinate) % 5
                lower = block.segment(start, length).entries
                ledger.bump(_keys.MAHLER_CF_CONTEXT_LOWER_FOLDS)
                product = _multiply(product, _multiply(baseline, lower, 25), 25)
        final_columns = tuple((column[0], column[1], column[2]) for column in columns)
        binding = (
            block,
            block._owner,
            block._epoch,
            slices,
            baseline,
            product,
            final_columns,
            reservation,
        )
        result = object.__new__(Pow5ContextAction)
        for name, value in (
            ("_block", block),
            ("_slices", slices),
            ("_baseline_context", baseline),
            ("_product", product),
            ("_columns", final_columns),
            ("_reservation", reservation),
            ("_binding", binding),
            ("_issuer", _ISSUER),
            ("_closed", False),
        ):
            object.__setattr__(result, name, value)
        ledger.bump(_keys.MAHLER_CF_CONTEXT_ACTIONS)
        return result
    except BaseException:
        reservation.close()
        raise
