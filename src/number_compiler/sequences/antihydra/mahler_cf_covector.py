"""Ordered algebraic CF demands on the authenticated decimal power-of-five law.

A complete word, a fixed band and a moving cut are different sources. A
return of the receiving form never issues a source word or a matrix period.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.covector_power import (
    Form,
    cyclic_pullback,
    five_grade,
)
from number_compiler.arithmetic.fields.floor_sum import floor_sum
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    homogeneous_pullback,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger

from . import mahler_cf_temporal_band as temporal


@dataclass(frozen=True, slots=True)
class CFProjection:
    coefficients: Form
    route: str
    opened_rows: int = 0
    opened_digits: int = 0
    # Orders refer to whole source cycles, only when actually evaluated.
    cycle_rows: int | None = None
    cycle_order: int | None = None
    differences: int = 0
    matrix_modulus: int | None = None


def _validate(
    exponent: int, rows: int, form: Form, ring: int | None, ledger: ResourceLedger
) -> None:
    require_integer(exponent, "initial power of five", 1)
    require_integer(rows, "CF row count", 0)
    if max(exponent.bit_length(), rows.bit_length()) > 4096:
        raise ValueError("CF coordinate exceeds its bit budget")
    if not is_exact_integer_tuple(form) or not 1 <= len(form) <= 65:
        raise ValueError("an integral CF form of degree 0..64 is required")
    if ring is not None:
        five_grade(ring)
    if type(ledger) is not ResourceLedger:
        raise TypeError("a CF query ledger is required")


def _bound(form: Form, ring: int | None, digits: int = 0) -> int:
    # A digit has infinity norm <=11. The coefficient l1 norm grows at
    # most by 11**degree per digit. Include all simultaneous scratch vectors.
    bits = max(t.bit_length() for t in form) + 16
    if ring is None:
        bits += 4 * digits * (len(form) - 1) + 4 * len(form)
    return 64 * 512 + 16 * len(form) * (bits + 128)


def _digit_character(form: Form, ring: int) -> Form | None:
    # M(a)=T**a J. If T fixes both F and J*F, every digit alternates these
    # two vectors. Check polynomial identities, never just point evaluations.
    swap = form[::-1]
    shear = Matrix2.upper_shear(1, ring)
    if homogeneous_pullback(form, shear) != form:
        return None
    if swap != form and homogeneous_pullback(swap, shear) != swap:
        return None
    return swap


def _log_bounds(base: int, scale: int) -> tuple[int, int]:
    # log((b+1)/(b-1)) = 2 sum_{i odd} 1/(i b**i). Each flooring
    # costs less than one unit. The final geometric tail costs < 3.
    power = scale // base
    low = terms = 0
    while power:
        low += power // (2 * terms + 1)
        terms += 1
        power //= base * base
    return 2 * low, 2 * (low + terms) + 3


def _digit_parity(start: int, rows: int, scratch: RunArithmeticWorkspace) -> int:
    # Sum the widths using log(5)/log(10)=(2L+H)/(3L+H) with
    # L=log(2), H=log(5/4). It decreases in L and increases in H.
    bits = 2 * (start + rows).bit_length() + 32
    for precision in (bits, 2 * bits, 4 * bits):
        scratch.require_bits(128 * (precision + 128))
        scale = 1 << precision
        lo, hi = _log_bounds(3, scale)
        small, big = _log_bounds(9, scale)
        a = 2 * hi + small
        b = 2 * lo + big
        left = floor_sum(rows, 3 * hi + small, a, start * a)
        right = floor_sum(rows, 3 * lo + big, b, start * b)
        if left == right:
            return (left + rows) & 1
    raise BlockContextBudgetExceeded("whole-row CF digit parity is unresolved")


def complete_character(
    exponent: int, rows: int, form: Form, modulus: int, *, ledger: ResourceLedger
) -> CFProjection:
    """Evaluate a certified two-state polynomial on complete unpadded rows."""
    _validate(exponent, rows, form, modulus, ledger)
    five_grade(modulus)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-complete-form")
    with scratch.scope():
        scratch.require_bits(_bound(form, modulus))
        form = tuple(c % modulus for c in form)
        if not rows:
            return CFProjection(form, "empty")
        swap = _digit_character(form, modulus)
        if swap is None:
            raise ValueError("complete CF form is outside the two-state character")
        odd = swap != form and _digit_parity(exponent, rows, scratch)
        return CFProjection(swap if odd else form, "digit-character")


def _stationary(cut: int, width: int, ring: int | None) -> Matrix2:
    # 5**n ends in 25 for n >= 2. Depth one sees the units digit alone.
    if cut == 1:
        return Matrix2.digit(6, ring)
    tens = Matrix2.digit(3, ring)
    return tens if width == 1 else tens.multiply(Matrix2.digit(6, ring))


def _quadratic_power(form: Form, linear: int, leading: int) -> bool:
    # Q(T,1)=leading*T^2-linear*T-1. Over Q the weight-zero
    # condition is Q F' = (degree/2) Q' F, coefficient by coefficient.
    d = len(form) - 1
    if d & 1:
        return False
    return all(
        -(i + 1) * (form[i + 1] if i < d else 0)
        - linear * (i - d // 2) * c
        + leading * (i - 1 - d) * (form[i - 1] if i else 0)
        == 0
        for i, c in enumerate(form)
    )


def _exact(
    cut: int, width: int, rows: int, form: Form, scratch: RunArithmeticWorkspace
) -> CFProjection:
    if cut > 2:
        raise ValueError("exact unbounded CF forms require a stationary band")
    # M(a) sends X^2-aXY-Y^2 to its negative. M(3)M(6) fixes
    # 2X^2-6XY-Y^2. Every power of either line acts by a sign.
    if _quadratic_power(form, 3 if cut == 2 and width == 1 else 6, width):
        alternating = width == 1 and (len(form) - 1) % 4 == 2
        value = tuple(-x for x in form) if alternating and rows & 1 else form
        return CFProjection(
            value,
            "quadratic-sign" if alternating else "quadratic-invariant",
            cycle_rows=1,
            cycle_order=2 if alternating else 1,
        )
    if rows * width > temporal.MAX_DIGIT_WORK:
        raise BlockContextBudgetExceeded("exact CF output exceeds the bounded power")
    scratch.require_bits(_bound(form, None, rows * width))
    action = _stationary(cut, width, None).power(rows)
    return CFProjection(homogeneous_pullback(form, action), "exact-stationary")


def _cycle(
    exponent: int, cut: int, width: int, period: int, tail: int, ring: int
) -> tuple[Matrix2, Matrix2, int]:
    if cut <= 2:
        return _stationary(cut, width, ring), Matrix2.identity(ring), 0
    if ring == 25 and cut >= 4:
        from .mahler_pow5_digit_receiver import Pow5DigitReceiver

        body, prefix, _ = Pow5DigitReceiver.settled_mod25_period(
            exponent, cut, width, tail
        )
        opened = period // 2
    else:
        body, prefix = temporal.fold_temporal_rows(
            exponent, cut, width, ring, period, tail
        )
        opened = period
    return Matrix2(body, ring), Matrix2(prefix, ring), opened


def _matrix_modulus(form: Form, ring: int) -> int:
    # x'=x mod 5^j implies x'^e=x^e mod 5^(j+v5(e)) for j>=1.
    # Intersect the two derivative contents of every live monomial.
    # The resulting matrix congruence survives both left and right joins.
    d = len(form) - 1
    common = gcd(ring, *(c * gcd(i, d - i) for i, c in enumerate(form)))
    return max(5, ring // common)


def settled_covector(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    coefficients: Form,
    modulus: int | None,
    *,
    ledger: ResourceLedger,
    max_observer_terms: int = 4096,
) -> CFProjection:
    """Pull back through the MSD-first product of successive fixed bands.

    A constant suffix and a digit character need no source acquisitions.
    Other requests use one certified cycle with a prefix snapshot or one
    bounded ordered remainder. A nonzero tail always acts on the right.
    """
    _validate(exponent, rows, coefficients, modulus, ledger)
    require_integer(cut, "settled decimal cut", 1, min(18, exponent))
    require_integer(width, "CF band width", 1, cut)
    require_integer(max_observer_terms, "CF source budget", 0)
    limit = min(max_observer_terms, temporal.MAX_DIGIT_WORK)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-settled-form")
    with scratch.scope():
        scratch.require_bits(
            _bound(coefficients, modulus)
            + 8 * (exponent.bit_length() + rows.bit_length())
        )
        form = (
            coefficients
            if modulus is None
            else tuple(c % modulus for c in coefficients)
        )
        if not rows or len(form) == 1 or not any(form):
            return CFProjection(form, "fixed")
        if modulus is None:
            return _exact(cut, width, rows, form, scratch)
        scale = gcd(modulus, *form)
        ring = modulus // scale
        reduced = tuple(t // scale for t in form)
        swap = _digit_character(reduced, ring)
        if swap is not None:
            value = swap if (width * rows) & 1 else reduced
            return CFProjection(tuple(scale * t for t in value), "digit-character")
        carrier = _matrix_modulus(reduced, ring)
        # When derivative divisibility kills the leading half-sheet change,
        # use the half cycle even at a higher output precision.
        period = 1 << max(0, cut - (3 if carrier == 5 else 2))
        reverse = False
        if cut >= 4:
            # A half cycle belongs to SL2(F5). Its 30th power is central.
            # For even degree, either central sign fixes the demand. Higher
            # grades see the square of the half cycle, then principal lifts.
            universal = 60 if carrier == 5 else 30 * (carrier // 5)
            if len(reduced) % 2 == 1:
                universal //= 2
            horizon = period * universal
            rows %= horizon
            if not rows:
                return CFProjection(form, "universal-return", matrix_modulus=carrier)
            if horizon - rows < min(rows, period) and (horizon - rows) * width <= limit:
                exponent += rows
                rows = horizon - rows
                reverse = True
        copies, tail = divmod(rows, period)
        if not copies:
            if tail * width > limit:
                raise BlockContextBudgetExceeded(
                    "CF remainder exceeds the source budget"
                )
            entries, _ = temporal.fold_temporal_rows(
                exponent, cut, width, carrier, tail, 0
            )
            if reverse:
                a, b, c, d = entries
                t = pow(a * d - b * c, -1, carrier)
                entries = d * t, -b * t, -c * t, a * t
            result = homogeneous_pullback(reduced, Matrix2(entries, ring))
            return CFProjection(
                tuple(scale * t for t in result),
                "inverse-remainder" if reverse else "ordered-remainder",
                tail,
                tail * width,
                matrix_modulus=carrier,
            )
        cost = 0 if cut <= 2 else period // 2 if carrier == 25 and cut >= 4 else period
        if cost * width > limit:
            raise BlockContextBudgetExceeded("CF cycle exceeds the source budget")
        body, prefix, opened = _cycle(exponent, cut, width, period, tail, carrier)
        power = cyclic_pullback(Matrix2(body.entries, ring), reduced, copies)
        result = power.coefficients
        if tail:
            result = homogeneous_pullback(result, Matrix2(prefix.entries, ring))
        return CFProjection(
            tuple(scale * t for t in result),
            power.route,
            opened,
            width * opened,
            period,
            power.order,
            power.differences,
            carrier,
        )
