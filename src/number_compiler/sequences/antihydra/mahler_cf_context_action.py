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
    apply_mod25_trace_zero_jet,
    multiply_entries,
)
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.resources.metric_keys import antihydra as _keys

if TYPE_CHECKING:
    from collections.abc import Iterable

    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )

_IDENTITY: MatrixEntries = (1, 0, 0, 1)
_BASIS: tuple[MatrixEntries, ...] = ((1, 0, 0, -1), (0, 1, 0, 0), (0, 0, 1, 0))
_ISSUER = object()
_MAX_INTERVALS = 128
_MAX_COEFFICIENTS = 4096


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


def _add_transported(
    columns: list[list[int]], prefix: MatrixEntries, incoming: Iterable[MatrixEntries]
) -> None:
    inverse = _inverse(prefix, 5)
    for column, change in zip(columns, incoming, strict=True):
        a, b, c, _ = _multiply(_multiply(prefix, change, 5), inverse, 5)
        column[0] = (column[0] + a) % 5
        column[1] = (column[1] + b) % 5
        column[2] = (column[2] + c) % 5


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

    def _authenticate(self) -> Pow5OrderedBlockSource:
        if self._issuer is not _ISSUER:
            raise ValueError("context action has no source authority")
        if self._closed:
            raise ValueError("context action is closed")
        source, epoch = self._block.context_source()
        if self._binding != (
            self._block,
            source,
            epoch,
            self._slices,
            self._baseline_context,
            self._product,
            self._columns,
            self._reservation,
        ):
            raise ValueError("context action was altered")
        return source

    def project(self, context: tuple[int, ...]) -> MatrixEntries:
        """Apply a projective determinant-compatible lift without reopening rows."""
        source = self._authenticate()
        requested = _matrix(context, "receiving context")
        baseline = self._baseline_context
        # Remove the scalar projective sheet before taking the trace-zero
        # lift. Scalars commute with every ordered lower action. A context
        # occurs once per slice, not once per coefficient in that slice.
        relative = _multiply(requested, _inverse(baseline, 25), 25)
        scalar = next(
            (unit for unit in (1, 7, 18, 24) if unit % 5 == relative[0] % 5),
            None,
        )
        if scalar is None:
            raise ValueError("receiving context changes its modulo-five phase")
        inverse_scalar = pow(scalar, -1, 25)
        relative = cast(
            MatrixEntries, tuple(value * inverse_scalar % 25 for value in relative)
        )
        delta = tuple(
            (value - unit) % 25 for value, unit in zip(relative, _IDENTITY, strict=True)
        )
        if any(value % 5 for value in delta):
            raise ValueError("receiving context changes its modulo-five phase")
        x, y, z, w = (value // 5 for value in delta)
        if _determinant(relative, 25) != 1 or (x + w) % 5:
            raise ValueError("receiving context changes its projective determinant")
        coordinates = (x, y, z)
        image = cast(
            "tuple[int, int, int]",
            tuple(
                sum(
                    self._columns[column][row] * coordinates[column]
                    for column in range(3)
                )
                % 5
                for row in range(3)
            ),
        )
        result = apply_mod25_trace_zero_jet(self._product, image)
        source.ledger.bump(_keys.MAHLER_CF_CONTEXT_LIFT_PROJECTIONS)
        factor = pow(scalar, len(self._slices), 25)
        return cast(MatrixEntries, tuple(factor * value % 25 for value in result))

    def then(self, following: Pow5ContextAction) -> Pow5ContextAction:
        """Join chronological actions for the same issued source and context."""
        if type(following) is not Pow5ContextAction:
            raise TypeError("context join requires an issued action")
        self._authenticate()
        following._authenticate()
        block = self._block
        baseline = self._baseline_context
        if following._block is not block or following._baseline_context != baseline:
            raise ValueError("context join changes its source or baseline")
        start, length = self._slices[-1]
        if following._slices[0][0] < start + length:
            raise ValueError("context join requires chronological disjoint intervals")
        slices = self._slices + following._slices
        if len(slices) > _MAX_INTERVALS or sum(length for _, length in slices) > (
            _MAX_COEFFICIENTS
        ):
            raise ValueError("context join exceeds its interval or coefficient budget")
        reservation = block.context_reservation()
        try:
            reservation.reserve(entries=1, nodes=64 + 2 * len(slices))
            columns = [list(column) for column in self._columns]
            _add_transported(
                columns,
                self._product,
                ((a, b, c, -a) for a, b, c in following._columns),
            )
            return _publish(
                block,
                slices,
                baseline,
                _multiply(self._product, following._product, 25),
                columns,
                reservation,
            )
        except BaseException:
            reservation.close()
            raise


def _publish(
    block: Pow5OrderedBlock,
    slices: tuple[tuple[int, int], ...],
    baseline: MatrixEntries,
    product: MatrixEntries,
    columns: list[list[int]],
    reservation: LedgerReservation,
) -> Pow5ContextAction:
    final_columns = tuple((column[0], column[1], column[2]) for column in columns)
    source, epoch = block.context_source()
    binding = (
        block,
        source,
        epoch,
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
    source.ledger.bump(_keys.MAHLER_CF_CONTEXT_ACTIONS)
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
    if type(slices) is not tuple or not 1 <= len(slices) <= _MAX_INTERVALS:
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
    if total > _MAX_COEFFICIENTS:
        raise ValueError("context action exceeds its coefficient budget")

    source, _ = block.context_source()
    ledger = source.ledger
    reservation = block.context_reservation()
    try:
        reservation.reserve(entries=1, nodes=64 + 2 * len(slices))
        with block.context_reservation() as work:
            work.reserve(nodes=64 + 2 * total)
            product = _IDENTITY
            columns = [[0, 0, 0] for _ in range(3)]
            for start, length in slices:
                _add_transported(columns, product, _BASIS)
                lower = block.segment(start, length).entries
                ledger.bump(_keys.MAHLER_CF_CONTEXT_LOWER_FOLDS)
                product = _multiply(product, _multiply(baseline, lower, 25), 25)
        return _publish(block, slices, baseline, product, columns, reservation)
    except BaseException:
        reservation.close()
        raise
