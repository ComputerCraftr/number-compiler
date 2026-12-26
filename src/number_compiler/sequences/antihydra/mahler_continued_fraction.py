"""Finite ordered continued-fraction projections of the decimal powers of five.

A band belongs to one exponent/cut clock and retains chronological row order.
The source certificate is the lifted dyadic value; equal observed rows alone
cannot authorize a repeat.
"""

from __future__ import annotations

import os
from contextlib import AbstractContextManager, nullcontext
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    is_exact_object_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.dyadic_cut import DyadicCut
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    compile_dyadic_ordered_band,
    fold_fixed_decimal_row,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import antihydra as _keys

if TYPE_CHECKING:
    from number_compiler.resources.process_cache import CacheLease

_BAND_NAMESPACE: Final = "mahler-cf-diagonal"
_BAND_VERSION: Final = "1"
_MAX_BAND_PRECISION: Final = 4096
_MAX_BAND_COORDINATE_BITS: Final = 4096
_MAX_BAND_COEFFICIENTS: Final = 4096
_BAND_ACTION_ISSUER = object()


def _checked_cached_band(lease: CacheLease, cut: int) -> tuple[int, Matrix2] | None:
    response = lease.get_issued((cut,), _BAND_ACTION_ISSUER, None)
    if response is None:
        return None
    if is_exact_object_tuple(response) and len(response) == 2:
        quotient, entries = response
        if type(quotient) is int and quotient >= 0 and is_exact_integer_tuple(entries):
            if len(entries) == 4:
                a, b, c, d = entries
                return quotient, Matrix2((a, b, c, d))
    raise ValueError("continued-fraction cache returned an invalid issued band")


def _drop_first_band_row(quotient: int, width: int, product: Matrix2) -> Matrix2:
    row = fold_fixed_decimal_row(
        quotient % 10**width, 10 ** (width - 1), Matrix2.identity()
    )
    a, b, c, d = row.entries
    sign = 1 if width % 2 == 0 else -1
    return Matrix2((sign * d, -sign * b, -sign * c, sign * a)).multiply(product)


def validate_cf_resources(ledger: ResourceLedger, shared_cache: bool) -> None:
    if type(ledger) is not ResourceLedger:
        raise TypeError("continued-fraction projection requires its query ledger")
    if type(shared_cache) is not bool:
        raise TypeError("shared cache selector must be Boolean")


def continuant_rows(matrix: Matrix2) -> tuple[tuple[int, int], tuple[int, int]]:
    a, b, c, d = matrix.entries
    return ((a, b), (c, d))


def _lift_multiplier(offset: int, precision: int) -> int:
    if offset.bit_length() <= precision:
        return int.__pow__(5, offset, 1 << precision)
    from number_compiler.arithmetic.fields.dyadic_unit_phase import (
        known_exponent_unit_suffix,
    )

    return known_exponent_unit_suffix(5, offset, precision, max_bits=precision)


def validate_band_coordinates(exponent: int, cut: int, width: int, rows: int) -> None:
    """Keep CLI admission consistent with the physical-band compiler."""
    require_integer(exponent, "source exponent", 1)
    if exponent.bit_length() > _MAX_BAND_COORDINATE_BITS:
        raise ValueError("continued-fraction source exponent exceeds its bit budget")
    require_integer(cut, "decimal cut", 1, exponent)
    require_integer(width, "band width", 1, min(cut, 128))
    require_integer(rows, "band rows", 1, _MAX_BAND_COEFFICIENTS)
    if rows * width > _MAX_BAND_COEFFICIENTS or cut + rows - 1 > _MAX_BAND_PRECISION:
        raise ValueError("continued-fraction band exceeds its finite source budget")


def continued_fraction_band(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    *,
    ledger: ResourceLedger,
    shared_cache: bool = True,
) -> dict[str, object]:
    """Project an exact ordered CF matrix from one certified physical band."""
    validate_cf_resources(ledger, shared_cache)
    validate_band_coordinates(exponent, cut, width, rows)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-band")
    scope: AbstractContextManager[CacheLease | None] = nullcontext()
    if shared_cache and (
        (exponent >= 1024 and rows >= 6 and rows * width >= 1024)
        or (exponent >= 64 and rows >= 9 and rows * width >= 992)
    ):
        from number_compiler.resources.process_cache import get_process_cache

        cache = get_process_cache()
        if cache.enabled:
            try:
                scope = cache.acquire(
                    _BAND_NAMESPACE,
                    _BAND_VERSION,
                    (exponent - cut, width, cut + rows - 1),
                )
            except BlockContextBudgetExceeded:
                # A process lease is optional. The query ledger still decides
                # whether the existing exact constructor can run.
                pass
    with scope as lease:
        with scratch.scope():
            action = _band_action(
                exponent, cut, width, rows, scratch, shared_cache, lease
            )
        packet: dict[str, object] = {
            "source_law": "decimal-powers-of-five",
            "clock_unit": "power-of-five-exponent",
            "exponent": exponent,
            "cut": cut,
            "width": width,
            "rows": rows,
        }
        if action is None:
            return {
                "status": "unavailable",
                "reason": "moving band leaves the significant source digits",
                **packet,
            }
        quotient, product, retained = action
        if lease is not None and not retained:
            lease.put_issued((cut,), (quotient, product.entries), _BAND_ACTION_ISSUER)
        return {
            "status": "available",
            **packet,
            "lifted_source": quotient,
            "coefficient_count": rows * width,
            "matrix": continuant_rows(product),
            "orientation": "msd-first-right-product",
            "authority_scope": "bounded-physical-diagonal-band",
        }


def _band_action(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    scratch: RunArithmeticWorkspace,
    shared_cache: bool,
    lease: CacheLease | None,
) -> tuple[int, Matrix2, bool] | None:
    precision = cut + rows - 1
    offset = exponent - cut
    # At ceil((precision-1)/2) the bound 5**k >= 2**(2*k)
    # already certifies the entire moving-cut span.
    guard_exponent = min(offset + 1, precision // 2)
    source_bits = exponent.bit_length() + 3 * guard_exponent
    if exponent <= _MAX_BAND_PRECISION:
        # Keep the existing reservations for the original coordinate range.
        source_bits = 3 * exponent
    direct_bits = 32 * (source_bits + cut + rows + 8 * rows * width + 128)
    if lease is not None:
        # The source binding fixes the diagonal origin, significant-width
        # inequality, and lift precision before deciding the requested cut.
        same = _checked_cached_band(lease, cut)
        if same is not None:
            quotient, matrix = same
            # These integers are owned by the issued cache record. Account for
            # the returned values, not the construction tree of a cold band.
            scratch.require_bits(
                quotient.bit_length()
                + sum(abs(entry).bit_length() for entry in matrix.entries)
            )
            scratch.ledger.bump(_keys.MAHLER_CF_BAND_WHOLE_HITS)
            return quotient, matrix, True
        previous = _checked_cached_band(lease, cut - 1) if cut > width else None
        following = _checked_cached_band(lease, cut + 1) if previous is None else None
        if previous is not None or following is not None:
            try:
                scratch.require_bits(direct_bits)
            except BlockContextBudgetExceeded:
                # The current query may still admit the exact fallback.
                pass
            else:
                if previous is not None:
                    q, action = previous
                    _, receiving = DyadicCut.split(q, 1)
                    result = _drop_first_band_row(q, width, action)
                    scratch.ledger.bump(_keys.MAHLER_CF_BAND_SUCCESSOR_HITS)
                    return receiving, result, False
                assert following is not None
                q, action = following
                # The cached band begins one row later at the same endpoint.
                # Recover the missing low lift bit at precisely the required
                # precision, then prepend the admitted first row.
                low = 10**width * _lift_multiplier(offset, cut + 1)
                quotient = DyadicCut(1, (low >> cut) & 1).recover(q)
                first = fold_fixed_decimal_row(
                    quotient % 10**width,
                    10 ** (width - 1),
                    Matrix2.identity(),
                )
                result = first.multiply(action)
                scratch.ledger.bump(_keys.MAHLER_CF_BAND_PREDECESSOR_HITS)
                return quotient, result, False

    scratch.require_bits(16 * (source_bits + cut + rows + 4 * width + 128))
    # Significant-width admission is invariant on the same ended diagonal.
    if pow(5, guard_exponent) < 1 << (precision - 1):
        return None
    base = 10**width
    quotient = base * _lift_multiplier(offset, precision) >> cut

    def reserve_action(_q: int, _count: int, retained_bits: int) -> None:
        # The direct admission bound already covers disjoint pending children
        # and their ordered products. Charge only additional retained motifs.
        scratch.require_bits(direct_bits + retained_bits)

    reuse_completed = (
        shared_cache
        and os.environ.get("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO") == "1"
    )
    memo = shared_cache and (width == 1 or (reuse_completed and rows * width >= 128))
    # Do not attempt an optional wide-band cache reservation that cannot
    # fit the existing exact projection budget. Preserve the old direct
    # admission under bounded ledgers, without an allocation/refusal round.
    if memo and width != 1 and scratch.ledger.max_nodes is not None:
        capacity = min(16, max(1, rows // 16))
        extra = capacity * 8 * (256 + min(rows, 64) * (16 * width + 1))
        if rows >= 128:
            extra += 8 * (rows + 4 * width + 64)
        needed = 16 + (direct_bits + extra + 63) // 64
        available = scratch.ledger.max_nodes - scratch.ledger.nodes + scratch.nodes
        memo = needed <= available
    try:
        if memo and reuse_completed:
            product = compile_dyadic_ordered_band(
                quotient,
                rows,
                width,
                reserve_action,
                use_memo=True,
                reuse_completed=True,
            )
        else:
            product = compile_dyadic_ordered_band(
                quotient, rows, width, reserve_action, use_memo=memo
            )
    except BlockContextBudgetExceeded:
        if not memo:
            raise
        # Optional memo admission must not reject a previously feasible
        # exact action. Retry before opening any children, without memo.
        product = compile_dyadic_ordered_band(
            quotient, rows, width, reserve_action, use_memo=False
        )
    return quotient, product, False
