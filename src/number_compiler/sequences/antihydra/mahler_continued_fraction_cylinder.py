"""Exact least CF prefix over the chronological powers-of-five stream."""

from __future__ import annotations

import os
import platform
from collections.abc import Callable
from contextlib import ExitStack
from dataclasses import dataclass
from fractions import Fraction
from sys import byteorder
from sys import platform as system_platform
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.kernels import native_continuant_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import antihydra as _keys
from number_compiler.sequences.antihydra import mahler_cf_fractional_path as fractional
from number_compiler.sequences.antihydra.mahler_cf_dyadic_terminal import (
    extend_dyadic,
)
from number_compiler.sequences.antihydra.mahler_continued_fraction import (
    continuant_rows,
    validate_cf_resources,
)

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_cf_dyadic_terminal import (
        Ratio,
        Terminal,
    )
    from number_compiler.sequences.antihydra.mahler_pow5_source import Pow5CFRow

_MAX_CYLINDER_HORIZON = 4096
_SPATIAL_CYLINDER_MIN_HORIZON = 64
_PREPARED_PREFIX_MIN_COUNT = 256


class _OrderedCFBlock(Protocol):
    @property
    def coefficient_count(self) -> int: ...

    @property
    def product(self) -> Matrix2: ...

    def segment(self, start: int, length: int) -> Matrix2: ...


@dataclass(frozen=True, slots=True)
class _PointedRowSlice:
    row: Pow5CFRow
    start: int
    coefficient_count: int

    @property
    def product(self) -> Matrix2:
        return self.segment(0, self.coefficient_count)

    def segment(self, start: int, length: int) -> Matrix2:
        require_integer(start, "pointed segment start", 0, self.coefficient_count)
        require_integer(
            length, "pointed segment length", 0, self.coefficient_count - start
        )
        return self.row.segment(self.start + start, length)


def _ordered_blocks(
    resources: ExitStack,
    ledger: ResourceLedger,
    scratch: RunArithmeticWorkspace,
    horizon: int,
    *,
    shared_cache: bool,
    prefix_cursor: bool = False,
) -> tuple[Callable[[int, int, int, Matrix2], _OrderedCFBlock], int | None]:
    # A packed request can hold both the current and staging grammar,
    # including their continuants. Tight or already occupied ledgers keep
    # the existing pointed admission, from its first source row onward.
    try:
        ledger.check_capacity(nodes=10_000, entries=512)
    except BlockContextBudgetExceeded:
        from number_compiler.sequences.antihydra.mahler_pow5_source import Pow5CFSource

        pointed = resources.enter_context(
            Pow5CFSource(ledger, shared_cache=shared_cache)
        )
        row: Pow5CFRow | None = None
        offset = 0

        def next_pointed(
            count: int, limit: int, _remaining: int, _prefix: Matrix2
        ) -> _PointedRowSlice:
            nonlocal row, offset
            if row is None or offset == row.width:
                row = pointed.next_row()
                offset = 0
            width = row.width
            scratch.require_bits(64 * (horizon + count + width + row.exponent + 128))
            length = 1 if width < 32 else min(width - offset, limit)
            block = _PointedRowSlice(row, offset, length)
            offset += length
            return block

        return next_pointed, None

    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )

    reciprocal = (
        prefix_cursor
        or horizon < _SPATIAL_CYLINDER_MIN_HORIZON
        or os.environ.get("NUMBER_COMPILER_ENABLE_CF_RECIPROCAL") == "1"
    )
    packed = resources.enter_context(
        Pow5OrderedBlockSource(
            ledger,
            shared_cache=shared_cache,
            spatial=not reciprocal,
            reciprocal=reciprocal,
        )
    )

    cursor = None
    if prefix_cursor:
        from number_compiler.sequences.antihydra.mahler_cf_prefix_cursor import (
            ReciprocalPrefixCursor,
        )

        cursor = ReciprocalPrefixCursor(packed, horizon)

    def next_packed(
        count: int, limit: int, remaining: int, prefix: Matrix2
    ) -> _OrderedCFBlock:
        scratch.require_bits(64 * (horizon + count + 128))
        # Widen undecided prefixes, then narrow the lookahead near the end
        # to avoid compiling rows beyond the likely decisive block.
        rows = 1 if count == 0 else max(1, min(4, (remaining + 127) // 128))
        block = (
            packed.next_block(rows, limit)
            if cursor is None
            else cursor.next_slice(rows, limit, prefix)
        )
        scratch.require_bits(64 * (horizon + count + block.coefficient_count + 128))
        return block

    return next_packed, None if cursor is None else cursor.target


def _interval(matrix: Matrix2) -> tuple[Fraction, Fraction]:
    q, previous_q, p, previous_p = matrix.entries
    if q <= 0 or q + previous_q <= 0:
        raise ArithmeticError("continued-fraction interval requires a source prefix")
    endpoints = Fraction(p, q), Fraction(p + previous_p, q + previous_q)
    low, high = sorted(endpoints)
    if low == high:
        raise ArithmeticError("continued-fraction continuant is singular")
    return low, high


@dataclass(frozen=True, slots=True)
class _ContinuantEndpoint:
    numerator: int
    denominator: int


def _ordered_interval(matrix: Matrix2, count: int) -> tuple[Ratio, Ratio]:
    q, r, p, s = matrix.entries
    if q <= 0 or q + r <= 0:
        raise ArithmeticError("continued-fraction interval requires a source prefix")
    if matrix.modulus is not None or q * s - r * p != (-1 if count & 1 else 1):
        raise ArithmeticError("source continuant lost its ordered determinant")
    # The owner issued a product of count determinant-minus-one generators.
    # Both column fractions are reduced by unimodularity, including their sum.
    # Its parity selects the endpoints without a GCD or a rational comparison.
    first = _ContinuantEndpoint(p, q)
    second = _ContinuantEndpoint(p + s, q + r)
    return (second, first) if count & 1 else (first, second)


def _prepared_prefix_contains(
    committed: Matrix2, action: fractional.FractionalPath
) -> Callable[[Matrix2, int], bool]:
    """Pull both guard boundaries through the same committed prefix."""
    q, previous_q, p, previous_p = committed.entries
    high_denominator = 2 * action.gain
    low_current = p * action.gain - q * action.lower
    low_previous = previous_p * action.gain - previous_q * action.lower
    high_current = p * high_denominator - q * action.upper
    high_previous = previous_p * high_denominator - previous_q * action.upper

    def contains(suffix: Matrix2, count: int) -> bool:
        u, previous_u, v, previous_v = suffix.entries
        following_u = u + previous_u
        following_v = v + previous_v
        # In the live convention q,p are the first column. Odd-length
        # continuants put the endpoint of the summed column first.
        if count & 1:
            return (
                following_u * low_current + following_v * low_previous >= 0
                and u * high_current + v * high_previous <= 0
            )
        return (
            u * low_current + v * low_previous >= 0
            and following_u * high_current + following_v * high_previous <= 0
        )

    return contains


def continued_fraction_cylinder(
    horizon: int,
    max_coefficients: int,
    *,
    ledger: ResourceLedger,
    shared_cache: bool = True,
) -> dict[str, object]:
    """Select the first exact coefficient prefix forcing the physical horizon."""
    validate_cf_resources(ledger, shared_cache)
    require_integer(horizon, "physical safety horizon", 0, _MAX_CYLINDER_HORIZON)
    require_integer(max_coefficients, "coefficient budget", 1, 100000)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-cylinder")
    reason = "continued-fraction coefficient budget exhausted"
    action = fractional.FractionalPath()
    count = 0
    prefix = Matrix2.identity()
    chart_scratch: RunArithmeticWorkspace | None = None
    chart_refused = False
    wide_refused = False
    native_terminal: Terminal | None = None
    if horizon >= 1024 and max_coefficients >= 128 and byteorder == "little":
        dyadic = os.environ.get("NUMBER_COMPILER_ENABLE_CF_DYADIC")
        batch = os.environ.get("NUMBER_COMPILER_ENABLE_CF_BATCH")
        if (
            dyadic == "1"
            and batch == "1"
            or dyadic is None
            and batch is None
            and system_platform == "darwin"
            and platform.machine().lower() in {"arm64", "aarch64"}
        ):
            candidate = getattr(native_continuant_module(), "fractional_batch", None)
            if callable(candidate):
                native_terminal = cast("Terminal", candidate)
    prefix_cursor = (
        horizon >= 256
        and max_coefficients >= 128
        and os.environ.get("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR") == "1"
    )
    with scratch.scope(), ExitStack() as resources:
        next_block, width_target = _ordered_blocks(
            resources,
            ledger,
            scratch,
            horizon,
            shared_cache=shared_cache,
            prefix_cursor=prefix_cursor,
        )
        strict_prefix = width_target is not None
        while count < max_coefficients:
            try:
                block = next_block(
                    count, max_coefficients - count, horizon - action.extent, prefix
                )
            except StopIteration:
                reason = "continued-fraction source exponent exceeds its bound"
                break
            length = block.coefficient_count
            product = prefix.multiply(block.product)
            # Partial windows can be folded without updating the physical
            # guard when width alone rules out the full horizon. At the
            # window boundary (or budget exhaustion), keep exact progress.
            if (
                width_target is not None
                and count + length < max_coefficients
                and not getattr(block, "at_window_end", True)
            ):
                q, r, _, _ = product.entries
                if q * (q + r) < width_target:
                    prefix = product
                    count += length
                    continue
            low: Ratio
            high: Ratio
            low, high = (
                _interval(product)
                if native_terminal is None
                else _ordered_interval(product, count + length)
            )
            use_chart = (
                not chart_refused
                and horizon >= 512
                and max_coefficients >= 128
                and action.extent >= 32
            )
            native_extended = False
            if native_terminal is not None:
                if chart_scratch is None:
                    chart_scratch = RunArithmeticWorkspace.for_ledger(
                        ledger, "mahler-cf-branch-chart"
                    )
                with chart_scratch.scope():
                    try:
                        chart_scratch.require_bits(fractional.BRANCH_CHART_SCRATCH_BITS)
                    except BlockContextBudgetExceeded:
                        native_terminal = None
                    else:
                        calls = extend_dyadic(
                            action,
                            low,
                            high,
                            horizon,
                            native_terminal,
                            scale_bits=488,
                            max_terminal=300,
                        )
                        ledger.bump(_keys.MAHLER_CF_NATIVE_GUARD_CALLS, calls)
                        native_extended = True
            if not native_extended and use_chart:
                if chart_scratch is None:
                    chart_scratch = RunArithmeticWorkspace.for_ledger(
                        ledger, "mahler-cf-branch-chart"
                    )
                with chart_scratch.scope():
                    wide = horizon >= 2048 and not wide_refused
                    try:
                        if wide:
                            try:
                                chart_scratch.require_bits(
                                    fractional.PACKED_CHART_SCRATCH_BITS
                                )
                            except BlockContextBudgetExceeded:
                                wide = False
                                wide_refused = True
                        if not wide:
                            chart_scratch.require_bits(
                                fractional.BRANCH_CHART_SCRATCH_BITS
                            )
                    except BlockContextBudgetExceeded:
                        # Optional pre-work capacity refusal leaves the exact
                        # source and its existing scalar action untouched.
                        chart_refused = True
                    else:
                        if wide:
                            action.packed_chart = fractional.packed_branch_chart()
                        else:
                            action.chart = fractional.branch_chart()
                        try:
                            action.extend(low, high, horizon)
                        finally:
                            action.chart = None
                            action.packed_chart = None
                if chart_refused:
                    action.extend(low, high, horizon)
            elif not native_extended:
                action.extend(low, high, horizon)
            if action.extent < horizon:
                prefix = product
                count += length
                continue
            if not action.contains(low, high):
                raise ArithmeticError(
                    "continued-fraction prefix lost its complete source guard"
                )

            # All previous blocks stopped before forcing the full horizon.
            # For the strict cursor, the width bound already rules out
            # every earlier cut. Otherwise the complete path fixes the
            # guard, which decides
            # which inside prefix is sufficient without replaying the path.
            lower = 0
            prepared = (
                _prepared_prefix_contains(prefix, action)
                if not strict_prefix
                and count >= _PREPARED_PREFIX_MIN_COUNT
                and length > 2
                and os.environ.get("NUMBER_COMPILER_ENABLE_CF_PREPARED_PREFIX") == "1"
                else None
            )
            lower_product = prefix if prepared is None else Matrix2.identity()
            selected_suffix: Matrix2 | None = None
            while not strict_prefix and lower + 1 < length:
                middle = (lower + length) // 2
                candidate = lower_product.multiply(block.segment(lower, middle - lower))
                if prepared is None:
                    smaller_low, smaller_high = (
                        _interval(candidate)
                        if native_terminal is None
                        else _ordered_interval(candidate, count + middle)
                    )
                    accepted = action.contains(smaller_low, smaller_high)
                    if accepted:
                        product = candidate
                        low, high = smaller_low, smaller_high
                else:
                    accepted = prepared(candidate, count + middle)
                    if accepted:
                        selected_suffix = candidate
                if accepted:
                    length = middle
                else:
                    lower = middle
                    lower_product = candidate
            if selected_suffix is not None:
                product = prefix.multiply(selected_suffix)
                low, high = (
                    _interval(product)
                    if native_terminal is None
                    else _ordered_interval(product, count + length)
                )
            endpoint_lower = Fraction(*action.endpoint(low))
            endpoint_upper = Fraction(*action.endpoint(high))
            return {
                "status": "available",
                "source_law": "decimal-powers-of-five",
                "clock_unit": "physical-recurrence-ticks",
                "horizon": horizon,
                "coefficient_count": count + length,
                "matrix": continuant_rows(product),
                "fraction_lower": {
                    "numerator": low.numerator,
                    "denominator": low.denominator,
                },
                "fraction_upper": {
                    "numerator": high.numerator,
                    "denominator": high.denominator,
                },
                "endpoint_lower": {
                    "numerator": endpoint_lower.numerator,
                    "denominator": endpoint_lower.denominator,
                },
                "endpoint_upper": {
                    "numerator": endpoint_upper.numerator,
                    "denominator": endpoint_upper.denominator,
                },
                "source_residue": action.residue(),
                "source_modulus": action.modulus,
                "weighted_innovation": action.innovation,
                "authority_scope": "bounded-cf-fractional-cylinder",
            }
    return {
        "status": "unknown",
        "reason": reason,
        "source_law": "decimal-powers-of-five",
        "coefficient_count": count,
        "certified_physical_ticks": action.extent,
    }
