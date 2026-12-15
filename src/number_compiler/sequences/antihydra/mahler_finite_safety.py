"""Bounded rational safety from one authenticated Mahler source."""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from os import environ
from typing import TYPE_CHECKING, TypedDict

from number_compiler.arithmetic.fields.branch_quotients import verify_mahler_prime_lanes
from number_compiler.arithmetic.fields.consumer_pullback import ExactRational
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
    MahlerFixedOddHarmonicRing,
)
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_odd_macro import MahlerOddToOddAction
from number_compiler.sequences.antihydra.mahler_return_laws import odd_return_clock
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
)

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.runtime import ArithmeticResult

_ODD_LOWER = ExactRational(1, 3)
_PRIME_SEAM = 7


class FiniteSafetyPacket(TypedDict):
    disposition: str
    requested_ticks: int
    completed_ticks: int
    first_unsafe_tick: int | None
    integer_endpoint: int
    fractional_endpoint: str
    clock_unit: str


def _admitted(source: int, fraction: Fraction, action: MahlerJointFutureAction) -> bool:
    return action.admits(
        source, ExactRational(fraction.numerator, fraction.denominator)
    )


def _advance(
    source: int, fraction: Fraction, action: MahlerJointFutureAction
) -> tuple[int, Fraction]:
    endpoint, tail = action.apply(
        source, ExactRational(fraction.numerator, fraction.denominator)
    )
    return endpoint, Fraction(tail.numerator, tail.denominator)


def _apply_odd_return(
    ring: MahlerFixedOddHarmonicRing,
    action: MahlerOddToOddAction,
    source: int,
    fraction: Fraction,
    copies: int,
    count: Callable[[str, int], None] | None,
) -> tuple[int, Fraction]:
    """Verify the finite next-odd seam before publishing the powered return."""
    joint = action.joint
    inlet = ExactRational(fraction.numerator, fraction.denominator)
    if (
        source != ring.source
        or not ring.admits(copies)
        or not action.integer_admits(source)
        or action.odd_events != copies
        or joint.extent != ring.exponent * copies
        or not joint.admits(source, inlet)
    ):
        raise ValueError("finite odd return lost its source or intermediate guard")
    tail = joint.fraction_endpoint(inlet)
    # A finite result can end before the receiving odd cell becomes unsafe.
    # In that case it has no joined next-odd claim.
    if tail < _ODD_LOWER:
        return joint.endpoint(source), Fraction(tail.numerator, tail.denominator)

    # The integer source ring supplies the receiving residues using its exact
    # dyadic word, before the fractional clock proposes a candidate exponent.
    prime = _PRIME_SEAM
    first = ring.odd_modulus_residue(prime, 1)
    last = first if copies == 1 else ring.odd_modulus_residue(prime, copies)
    q = odd_return_clock(inlet, max_extent=joint.extent)
    if q is None:
        raise ValueError("finite odd return lost its fractional clock")
    check = verify_mahler_prime_lanes(
        q, ((prime, (-3 * source - 1) % prime, (-3 * first - 1) % prime),)
    )
    if count is not None:
        count("mahler_finite_prime_seam_checks", 1)
    if check.status != "consistent" or q != ring.exponent:
        raise ValueError("fractional clock and source-issued odd return disagree")
    # The degree-zero centered Laurent action supplies the affine numerator.
    # Compare its ordered receiving port before materializing the endpoint.
    if (
        joint.gain * (source % prime) + joint.innovation - joint.source_modulus * last
    ) % prime:
        raise ValueError("powered odd return changed its receiving prime seam")
    endpoint = joint.endpoint(source)
    if count is not None:
        count("mahler_finite_verified_macro_applications", 1)
        count("mahler_finite_verified_macro_ticks", joint.extent)
    return endpoint, Fraction(tail.numerator, tail.denominator)


def _first_zero_failure(fraction: Fraction, span: int) -> int:
    """Locate the first failed half-open cut of a source-admitted zero run."""
    lo, hi = 0, span
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 2 * fraction.numerator * 3**mid < fraction.denominator * (1 << mid):
            lo = mid
        else:
            hi = mid
    return hi


def _first_odd_failure(fraction: Fraction, span: int) -> int:
    if fraction < Fraction(1, 3):
        return 1
    if span == 1:
        raise ArithmeticError("a safe odd step has no failing cut")
    return 1 + _first_zero_failure((3 * fraction - 1) / 2, span - 1)


def _admitted_odd_returns(
    ring: MahlerFixedOddHarmonicRing, source: int, fraction: Fraction, copies: int
) -> int:
    """Find the longest safe prefix when the complete repeated action failed."""
    lo, hi = 0, copies
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if _admitted(source, fraction, ring.action(mid).joint):
            lo = mid
        else:
            hi = mid
    return lo


def certify_finite_safety(
    source: int,
    tail: Fraction,
    horizon: int,
    *,
    reserve_bits: Callable[[int], None],
    count: Callable[[str, int], None] | None = None,
) -> FiniteSafetyPacket:
    """Evaluate an exact finite rational inlet and retain only its safe endpoint.

    The run factory admits each supplied source. A failed action is descended
    by its guarded repeat and the exact even-run threshold.
    """
    if type(source) is not int or source <= 0 or type(tail) is not Fraction:
        raise TypeError("finite safety requires a positive source and exact fraction")
    if type(horizon) is not int or not 0 <= horizon <= MAX_MAHLER_SOURCE_EXTENT:
        raise ValueError("finite safety horizon must be between 0 and 4096 ticks")
    if not callable(reserve_bits):
        raise TypeError("finite safety requires a scratch reservation owner")
    current, fraction, completed = source, tail, 0
    failure: int | None = None
    if not 0 <= fraction < Fraction(1, 2):
        failure = 0
    while failure is None and completed < horizon:
        remaining = horizon - completed
        reserve_bits(
            32
            * (
                current.bit_length()
                + abs(fraction.numerator).bit_length()
                + fraction.denominator.bit_length()
                + 8 * remaining
                + 128
            )
        )
        if (
            completed == 0
            and environ.get("NUMBER_COMPILER_ENABLE_MAHLER_DIGIT_REFUSAL") == "1"
        ):
            from number_compiler.sequences.antihydra.mahler_digit_graph import (
                fine_port_class,
                select_digit_edge,
            )

            edge = select_digit_edge(current, fraction)
            if edge is None:
                failure = 1
                break
            # Class 1 proves no two-step continuation from the entire cell.
            # Publish the single admitted edge via the existing joint owner.
            if remaining >= 2 and fine_port_class(current, fraction) == 1:
                current, fraction = _advance(
                    current, fraction, MahlerJointFutureAction.bit(current & 1)
                )
                completed = 1
                failure = 2
                break
        ring: MahlerFixedOddHarmonicRing | None = None
        odd_action: MahlerOddToOddAction | None = None
        copies = 0
        if current & 1:
            if fraction < Fraction(1, 3):
                failure = completed + 1
                break
            exponent = v2_positive(3 * current + 1)
            if exponent == 1 and remaining >= 2:
                # The admitted odd image is in [0, 1/4). Its next
                # source is odd, whose guard begins at 1/3.
                current, fraction = _advance(
                    current, fraction, MahlerJointFutureAction.bit(1)
                )
                completed += 1
                failure = completed + 1
                break
            if exponent <= remaining:
                ring = MahlerFixedOddHarmonicRing.from_source(current)
                if ring.source != current or ring.exponent != exponent:
                    raise ValueError("finite odd return lost its source or phase")
                copies = min(ring.capacity, remaining // exponent)
                if copies < 1:
                    raise ArithmeticError("odd source has no admitted return")
                odd_action = ring.action(copies)
                action = odd_action.joint
            else:
                action = MahlerJointFutureAction.bit(1).then(
                    MahlerJointFutureAction.zero_run(remaining - 1)
                )
        else:
            action = MahlerJointFutureAction.zero_run(
                min(v2_positive(current), remaining)
            )
        if not action.integer_admits(current):
            raise ArithmeticError("finite action has another source cylinder")
        if _admitted(current, fraction, action):
            if ring is not None and odd_action is not None:
                current, fraction = _apply_odd_return(
                    ring, odd_action, current, fraction, copies, count
                )
            else:
                current, fraction = _advance(current, fraction, action)
            completed += action.extent
            continue
        if ring is None:
            failure_in_action = (
                _first_odd_failure(fraction, action.extent)
                if current & 1
                else _first_zero_failure(fraction, action.extent)
            )
        else:
            safe_returns = _admitted_odd_returns(ring, current, fraction, copies)
            if safe_returns:
                prior = ring.action(safe_returns)
                current, fraction = _apply_odd_return(
                    ring, prior, current, fraction, safe_returns, count
                )
                completed += prior.extent
            failure_in_action = _first_odd_failure(fraction, ring.exponent)
        safe_steps = failure_in_action - 1
        if safe_steps:
            prefix = (
                MahlerJointFutureAction.bit(1).then(
                    MahlerJointFutureAction.zero_run(safe_steps - 1)
                )
                if current & 1
                else MahlerJointFutureAction.zero_run(safe_steps)
            )
            current, fraction = _advance(current, fraction, prefix)
            completed += safe_steps
        failure = completed + 1
    return {
        "disposition": "safe-prefix" if failure is None else "unsafe",
        "requested_ticks": horizon,
        "completed_ticks": completed,
        "first_unsafe_tick": failure,
        "integer_endpoint": current,
        "fractional_endpoint": str(fraction),
        "clock_unit": "physical-recurrence-ticks",
    }


def finite_safety(
    result: ArithmeticResult, tail: Fraction, horizon: int
) -> FiniteSafetyPacket:
    """Bind the finite safety calculation to a live Antihydra occurrence."""
    from number_compiler.sequences.antihydra.runtime import ArithmeticResult

    if type(result) is not ArithmeticResult:
        raise TypeError("finite safety requires an issued Antihydra result")
    result.require_source()
    scratch = RunArithmeticWorkspace.for_ledger(result.ledger, "mahler_finite_safety")
    with scratch.scope():
        return certify_finite_safety(
            result.h - 1,
            tail,
            horizon,
            reserve_bits=scratch.require_bits,
            count=result.source_term.engine.count,
        )
