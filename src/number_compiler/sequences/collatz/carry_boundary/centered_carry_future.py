"""Source-bound, finite carry observations on an all-odd Collatz suffix."""

from __future__ import annotations

import os
import sys
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.dyadic_unit_phase import (
    MAX_DYADIC_PHASE_PRECISION,
    DyadicCoupledStride,
    DyadicUnitPhase,
)
from number_compiler.kernels import native_collatz_carry_module
from number_compiler.resources.metric_keys import collatz as _keys

if TYPE_CHECKING:
    from number_compiler.sequences.collatz.carry_boundary.coupled_carry_cartier import (
        CarryHermiteCoefficient,
    )

_SparseKernel = Callable[[int, int, int, int, int], int | None]
_WorkCounter = Callable[[str, int], None]
_NATIVE_CARRY_WORD_BITS = 32
_PACKED_CARRY_WORD_BITS = 64


@dataclass(frozen=True, slots=True)
class GuardedCenteredValuationBellman:
    """Remaining valuation for admitted two-odd returns."""

    initial_guaranteed_v2: int

    def __post_init__(self) -> None:
        if (
            type(self.initial_guaranteed_v2) is not int
            or self.initial_guaranteed_v2 < 0
        ):
            raise ValueError("centered valuation must be nonnegative")

    def after_returns(self, returns: int) -> int | None:
        if type(returns) is not int or returns < 0:
            raise ValueError("return count must be nonnegative")
        remaining = self.initial_guaranteed_v2 - 2 * returns
        return remaining if remaining >= 0 else None


@dataclass(frozen=True, slots=True)
class CarryEventHits:
    homogeneous: int | None = None
    corrected: int | None = None


@dataclass(frozen=True, slots=True)
class CenteredCarryFuture:
    """Carry columns of the centered source over an admitted all-odd span."""

    centered: int
    precision: int
    headroom: int

    @classmethod
    def from_normalized_source(cls, source: int, precision: int) -> CenteredCarryFuture:
        if type(source) is not int or source < 1 or not source & 1:
            raise ValueError("centered carry future requires a positive odd source")
        if type(precision) is not int or precision < 1:
            raise ValueError("centered carry precision must be positive")
        centered = source + 1
        headroom = (centered & -centered).bit_length() - 1
        if precision - headroom > MAX_DYADIC_PHASE_PRECISION:
            raise ValueError("dyadic phase precision is outside the supported bound")
        return cls(centered, precision, headroom)

    @property
    def period(self) -> int:
        """Joint multiplier period at the cuts above the source valuation."""
        active = max(1, self.precision - self.headroom)
        bases: tuple[Literal[3, 5, 15], ...] = (3, 5, 15)
        return max(
            DyadicUnitPhase.from_exponent(base, 0, active).order for base in bases
        )

    def hermite_section(
        self,
        demands: tuple[tuple[int, int], ...],
        *,
        start: int,
        stride_log: int,
        levels: int,
        order: int,
        sigma: int = 1,
        max_states: int = 8192,
        reserve_bits: Callable[[int], None],
        first: int = 1,
        last: int | None = None,
    ) -> CarryHermiteCoefficient:
        """Demand-first carry/digit/wrap readout of the admitted odd source.

        Port indices 0..3: corrected 3 and homogeneous 3/5/15 carries.
        Port 4: staged 5-after-3 wrap; ports 5..7: homogeneous output bits.
        The absolute exponent section is contained in [first,last], itself
        contained in the valuation guard. No exact affine field is required.
        """
        from number_compiler.sequences.collatz.carry_boundary.coupled_carry_cartier import (
            coupled_bits,
            hermite_coefficient,
        )

        if (
            any(
                type(x) is not int
                for x in (start, stride_log, levels, order, sigma, max_states, first)
            )
            or start < first
            or first < 1
            or stride_log < 1
            or levels < 0
            or order < 0
            or sigma not in (-1, 1)
            or max_states < 1
            or not callable(reserve_bits)
            or type(demands) is not tuple
            or not demands
            or any(
                type(d) is not tuple
                or len(d) != 2
                or type(d[0]) is not int
                or d[0] not in range(8)
                or type(d[1]) is not int
                or not 0 <= d[1] < self.precision
                for d in demands
            )
        ):
            raise ValueError("invalid source-issued carry Hermite demand")
        if last is None:
            last = self.headroom
        if type(last) is not int or not first <= last <= self.headroom:
            raise ValueError("carry Hermite source guard is not authenticated")
        remaining = last - start
        # Reject large out-of-guard sections before allocating their extent.
        if remaining < 0 or (
            levels
            and (
                stride_log + levels - 1 >= remaining.bit_length()
                or ((1 << levels) - 1) << stride_log > remaining
            )
        ):
            raise ValueError("carry Hermite section exceeds certified future")
        width = max(0, max(c + int(p >= 5) for p, c in demands) - self.headroom)
        base_scratch = 32 * (
            self.centered.bit_length()
            + len(demands) * (width + 128)
            + order.bit_length()
            + start.bit_length()
            + 256
        )
        reserve_bits(base_scratch)
        if (
            self.centered <= 0
            or (self.centered & -self.centered).bit_length() - 1 != self.headroom
        ):
            raise ValueError("carry Hermite source guard is not authenticated")
        low = ((self.centered >> self.headroom) & ((1 << width) - 1)) if width else 0
        actions = coupled_bits(
            low, tuple((p, c - self.headroom) for p, c in demands), start, stride_log
        )
        return hermite_coefficient(
            actions,
            start,
            stride_log,
            levels,
            order,
            sigma,
            max_states=max_states,
            reserve_bits=lambda bits: reserve_bits(base_scratch + bits),
        )

    def first_same_time_even(
        self,
        cuts: tuple[int, ...],
        *,
        horizon: int,
        max_phase_states: int,
        reserve_bits: Callable[[int], None],
        include_correction: bool,
        bump_work: _WorkCounter | None = None,
    ) -> CarryEventHits:
        if horizon > self.headroom:
            raise ValueError("future carry horizon exceeds certified odd headroom")
        if horizon == 0:
            return CarryEventHits()
        # Below the source valuation every centered input digit is zero and
        # the moving correction has not crossed the cut.  These cuts cannot
        # constrain either lane at any tick in the admitted interval.
        if all(cut <= self.headroom for cut in cuts):
            return CarryEventHits(1, 1 if include_correction else None)
        reserve_bits(
            8 * (self.precision + self.centered.bit_length() + len(cuts) * 65 + 64)
        )
        # Strip the common source valuation BEFORE choosing the multiplier
        # ring. For every remaining cut j, the exact carry parity depends
        # only on the odd inlet modulo 2**j and the unit modulo 2**(j+1).
        boundaries = sorted(
            {cut - self.headroom for cut in cuts if cut > self.headroom}
        )
        active_width = boundaries[-1] + 1
        odd_source = (self.centered >> self.headroom) & ((1 << active_width) - 1)
        prefix = 0
        for cut in boundaries:
            if cut != prefix + 1:
                break
            prefix = cut
        period = 1 << max(1, active_width - 2)
        if prefix >= 2 or (prefix and len(boundaries) > 1):
            # At cut j, even carry is equivalent to equality of bit j in
            # a**t * odd_source and odd_source (a is odd). Bit 0 already
            # agrees. Consecutive cuts 1..prefix therefore force the common
            # unit return modulo 2**(prefix+1), since the inlet is odd.
            # The corrected 3 lane is incompatible with the homogeneous
            # 15 lane at cut 1: 3 and 15 have the same power modulo 4.
            # This is an exact congruence, not a search over its occurrences.
            stride = 1 << max(1, prefix - 1)
            if stride > horizon:
                return CarryEventHits()
            if prefix == len(boundaries):
                return CarryEventHits(stride)
            # Sparse constraints above the closed prefix remain open. Work
            # only on the surviving unit subgroup, with the phase budget
            # counting its distinct states, not the discarded time prefix.
            return CarryEventHits(
                _first_subgroup_even(
                    odd_source,
                    boundaries[prefix:],
                    active_width,
                    stride,
                    horizon,
                    period,
                    max_phase_states,
                    reserve_bits=reserve_bits,
                    bump_work=bump_work,
                )
            )
        # Keep the small scalar route (including its phase-budget contract)
        # for isolated/open cuts, but evaluate it in the reduced unit ring.
        segments = _carry_segments(odd_source, boundaries)
        mask = (1 << active_width) - 1
        multiplier3 = multiplier5 = 1
        homogeneous = corrected = None
        limit = min(horizon, period, max_phase_states)
        for tick in range(1, limit + 1):
            multiplier3 = multiplier3 * 3 & mask
            multiplier5 = multiplier5 * 5 & mask
            plain_match = homogeneous is None
            corrected_match = include_correction and corrected is None
            carry = 0
            for span, digits in segments:
                carry = (multiplier3 * digits + carry) >> span
                parity = carry & 1
                plain_match = plain_match and parity == 0
                # In the admitted all-odd interval t<=v2(source+1),
                # the -2**t correction flips every active carry parity.
                corrected_match = corrected_match and parity == 1
                if not (plain_match or corrected_match):
                    break
            if (
                (plain_match or corrected_match)
                and _even_carry_row(multiplier5, segments)
                and _even_carry_row(multiplier3 * multiplier5 & mask, segments)
            ):
                if plain_match:
                    homogeneous = tick
                if corrected_match:
                    corrected = tick
                if homogeneous is not None and (
                    not include_correction or corrected is not None
                ):
                    return CarryEventHits(homogeneous, corrected)
        if limit < min(horizon, period):
            raise ValueError("future carry phase budget exceeded")
        return CarryEventHits(homogeneous, corrected)


def _carry_segments(source: int, boundaries: list[int]) -> list[tuple[int, int]]:
    segments: list[tuple[int, int]] = []
    previous = 0
    for cut in boundaries:
        span = cut - previous
        segments.append((span, (source >> previous) & ((1 << span) - 1)))
        previous = cut
    return segments


def _first_subgroup_even(
    source: int,
    boundaries: list[int],
    width: int,
    stride: int,
    horizon: int,
    period: int,
    budget: int,
    *,
    reserve_bits: Callable[[int], None],
    bump_work: _WorkCounter | None = None,
) -> int | None:
    """Search the residual unit quotient with an optional affine section."""
    if type(stride) is not int or stride < 1 or stride & (stride - 1):
        raise ValueError("carry subgroup stride must be a positive power of two")
    exponent = stride.bit_length() - 1
    phase_stride: DyadicCoupledStride | None = None
    if (
        os.environ.get("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER") == "1"
        and exponent >= 1
        and width <= 2 * (exponent + 2)
    ):
        from number_compiler.sequences.collatz.carry_boundary.coupled_carry_cartier import (
            coupled_bits,
            first_positive_zero,
        )

        base_scratch = 32 * (width + len(boundaries) * (width + 128) + 256)
        try:
            reserve_bits(base_scratch)
            demands = tuple((port, cut) for port in (1, 2, 3) for cut in boundaries)
            phase_stride = DyadicCoupledStride(width, exponent)
            actions = coupled_bits(source, demands, 0, exponent, stride=phase_stride)
            result = first_positive_zero(
                actions,
                max_states=budget,
                reserve_bits=lambda bits: reserve_bits(base_scratch + bits),
                max_index=min(horizon, period) // stride,
            )
        except BlockContextBudgetExceeded:
            pass
        except ValueError as error:
            if "phase budget exceeded" not in str(error):
                raise
        else:
            return (
                result * stride
                if result is not None and result * stride <= horizon
                else None
            )

    modulus = 1 << width
    mask = modulus - 1
    if phase_stride is None:
        step3, step5 = pow(3, stride, modulus), pow(5, stride, modulus)
    else:
        step3, step5 = phase_stride.multiplier(3), phase_stride.multiplier(5)
    extent = min(horizon, period) // stride
    limit = min(extent, budget)
    if width <= _PACKED_CARRY_WORD_BITS and len(boundaries) >= 2 and limit >= 128:
        cuts = sum(1 << cut for cut in boundaries)
        # The carry-mask identity has no machine word premise. The ABI for
        # the native scalar still accepts only unsigned 32-bit operands.
        native = _sparse_kernel(limit) if width <= _NATIVE_CARRY_WORD_BITS else None
        if native is None:
            found = _first_packed_phase(source, cuts, mask, step3, step5, limit)
            if bump_work is not None:
                bump_work(_keys.SPARSE_CARRY_PYTHON_PHASES, found or limit)
        else:
            found = native(source, cuts, step3, step5, limit)
            if found is not None and not 1 <= found <= limit:
                raise RuntimeError("native sparse carry returned an out-of-range phase")
            if bump_work is not None:
                bump_work(_keys.SPARSE_CARRY_NATIVE_CALLS, 1)
                bump_work(_keys.SPARSE_CARRY_NATIVE_PHASES, found or limit)
    else:
        found = _first_segmented_phase(source, boundaries, mask, step3, step5, limit)
    if found is not None:
        return found * stride
    if extent > budget:
        raise ValueError("future carry phase budget exceeded")
    return None


def _sparse_kernel(limit: int) -> _SparseKernel | None:
    if (
        not 512 <= limit <= 4096
        or sys.platform != "darwin"
        or os.uname().machine != "arm64"
        or os.environ.get("NUMBER_COMPILER_ENABLE_COLLATZ_CARRY", "1") != "1"
    ):
        return None
    module = native_collatz_carry_module()
    return None if module is None else cast(_SparseKernel, module.first_sparse_phase)


def _first_packed_phase(
    source: int, cuts: int, mask: int, step3: int, step5: int, limit: int
) -> int | None:
    """Use the source bits at the residual cuts for all three odd gains."""
    required = source & cuts
    # Advance the first product directly. The 5 multiplier is also the
    # relative action from the 3 row to the 15 row at each phase.
    row3 = source
    m5 = 1
    for phase in range(1, limit + 1):
        row3 = row3 * step3 & mask
        m5 = m5 * step5 & mask
        if (
            row3 & cuts == required
            and (m5 * source) & cuts == required
            and (row3 * m5) & cuts == required
        ):
            return phase
    return None


def _first_segmented_phase(
    source: int, boundaries: list[int], mask: int, step3: int, step5: int, limit: int
) -> int | None:
    segments = _carry_segments(source, boundaries)
    m3 = m5 = 1
    for phase in range(1, limit + 1):
        m3 = m3 * step3 & mask
        m5 = m5 * step5 & mask
        if (
            _even_carry_row(m3, segments)
            and _even_carry_row(m5, segments)
            and _even_carry_row(m3 * m5 & mask, segments)
        ):
            return phase
    return None


def _even_carry_row(multiplier: int, segments: list[tuple[int, int]]) -> bool:
    carry = 0
    for span, digits in segments:
        carry = (multiplier * digits + carry) >> span
        if carry & 1:
            return False
    return True
