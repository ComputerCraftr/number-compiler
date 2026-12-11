"""Source-checked rational rotor for one bounded modular CF band."""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import is_exact_integer_tuple
from number_compiler.arithmetic.fields.ordered_matrix import append_decimal_value
from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import SettledPow5Inlet

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries


@dataclass(frozen=True, slots=True)
class RotorPrefix:
    matrix: MatrixEntries
    matched_rows: int
    opened_rows: int
    matrix_joins: int
    report: dict[str, object]


@dataclass(frozen=True, slots=True)
class WholeBandRotor:
    """An admitted finite cyclic word for the complete physical band."""

    numerator: int
    denominator: int
    width: int
    period: int
    matched_rows: int


def select_whole_band_rotor(
    source: SettledPow5Inlet, width: int, rows: int
) -> WholeBandRotor | None:
    """Derive the reference from the actual source, before opening any row.

    If x is the lower fraction and f the repeating band fraction, equal
    floor(5**h*x) and floor(5**h*f) is a monotone shared-drive predicate.
    At its first failure the difference is in [-4,4], so cannot vanish
    modulo the decimal band radix. No phase mask or physical row list.
    The candidate alphabet is explicitly bounded to 32 cyclic phases.
    """
    if rows < 2:
        return None
    radix = 10**width
    scale = 10 ** (source.cut - width)
    value, lower = divmod(source.decimal_cut(source.cut), scale)
    if value == radix - 1:
        return None
    common = gcd(value, radix - 1)
    numerator, denominator = value // common, (radix - 1) // common
    gap = abs(lower * denominator - numerator * scale)
    # A q-denominator rotor of period p needs q <= 5**p-1.  Bound p
    # from below before probing the finite cyclic phase.  If the lower
    # seam already fails at that bound, no complete saved return exists.
    lower_period = max(1, (denominator.bit_length() + 2) // 3)
    if lower_period >= rows or lower_period > 32:
        return None
    if gap and gap * 5**lower_period >= scale * denominator:
        return None
    phase = 5 * numerator % denominator
    period = 1
    while phase != numerator and period < min(32, rows):
        phase = 5 * phase % denominator
        period += 1
    if phase != numerator or period >= rows:
        return None
    if not gap:
        protected = rows
    else:
        # A nonzero rational gap is at least 1/(scale*denominator).
        # Thus h need not grow with the requested temporal horizon.
        high = min(rows, (scale * denominator).bit_length())

        def agrees(h: int) -> bool:
            gain = int(5**h)
            return bool(gain * lower // scale == gain * numerator // denominator)

        if not agrees(period):
            return None
        if agrees(high):
            protected = high
        else:
            low = period
            while high - low > 1:
                middle = (low + high) // 2
                if agrees(middle):
                    low = middle
                else:
                    high = middle
            protected = high
    if protected <= period:
        return None
    return WholeBandRotor(numerator, denominator, width, period, protected)


def fold_whole_band_rotor(
    rotor: WholeBandRotor, modulus: int
) -> tuple[MatrixEntries, int]:
    """Contract the admitted ordered reference cycle once and power it."""
    from number_compiler.arithmetic.fields.ordered_matrix import (
        Matrix2,
        fold_fixed_decimal_row,
    )

    radix = 10**rotor.width
    phase = rotor.numerator
    copies, remainder = divmod(rotor.matched_rows, rotor.period)
    period = Matrix2.identity(modulus)
    prefix = period
    for index in range(rotor.period):
        if index == remainder:
            prefix = period
        value = radix * phase // rotor.denominator
        period = fold_fixed_decimal_row(value, radix // 10, period)
        phase = 5 * phase % rotor.denominator
    if phase != rotor.numerator:
        raise ArithmeticError("protected rotor did not return")
    # Determinant +/-1 matrices over mod 5/25 have exponent dividing
    # 120/600, respectively. Only the endpoint is requested here.
    action, joins = period.power_with_work(copies % (120 if modulus == 5 else 600))
    if remainder:
        action = action.multiply(prefix)
        joins += 1
    return action.entries, joins


def validate_rotor(
    request: object, cut: int, width: int, rows: int
) -> tuple[int, int, int, int, int]:
    """Validate the reference phase and its physical placement once per inlet."""
    if not is_exact_integer_tuple(request) or len(request) != 5:
        raise ValueError("rotor requires R,Q,CUT,WIDTH,ROWS")
    initial, denominator, inner_cut, inner_width, span = request
    if not (
        0 < denominator
        and denominator.bit_length() <= 4096
        and gcd(denominator, 10) == 1
        and 0 <= initial < denominator
        and 1 <= inner_width <= inner_cut <= cut
        and inner_cut - inner_width >= cut - width
        and 0 < span == rows <= 4096
    ):
        raise ValueError("rotor phase or placement is outside the source band")
    return initial, denominator, inner_cut, inner_width, span


def _ceil_log5(value: int) -> int:
    """Smallest exponent h such that 5**h covers a positive integer."""
    low, high = 0, (value.bit_length() + 1) // 2
    while low < high:
        middle = (low + high) // 2
        if 5**middle >= value:
            high = middle
        else:
            low = middle + 1
    return low


def _first_signed_exit(
    initial: int, end_phase: int, denominator: int, place: int, rows: int, defect: int
) -> tuple[int, int]:
    """Find the earliest signed threshold failure without replaying the drive."""
    if not defect:
        return rows, 0
    if defect < 0 and initial == 0:
        return 0, 0

    required = -defect if defect < 0 else defect + 1
    lower_h = _ceil_log5((required + denominator - 1) // denominator)
    if lower_h >= rows:
        return 0, 0
    lower_scale = int(5**lower_h)
    scaled = (required + lower_scale - 1) // lower_scale
    max_k = min(rows - 1 - lower_h, _ceil_log5(scaled))
    inverse = pow(5, -1, denominator)
    anchor = end_phase * pow(inverse, lower_h, denominator) % denominator
    probes = 0

    def matches(k: int) -> bool:
        nonlocal probes
        phase = anchor * pow(inverse, k, denominator) % denominator
        remainder = place * phase % denominator
        distance = remainder if defect < 0 else denominator - remainder
        probes += 1
        return distance * int(5**k) >= scaled

    if not matches(max_k):
        return 0, probes
    low, high = 0, max_k
    while low < high:
        middle = (low + high) // 2
        if matches(middle):
            high = middle
        else:
            low = middle + 1
    # The zero phase was handled above, so capacities grow monotonically
    # under the inverse phase. Verify the selected and adjacent thresholds.
    if not matches(low) or low and matches(low - 1):
        raise ArithmeticError("rotor signed threshold lost its physical seam")
    first_matching_h = lower_h + low
    return min(rows, rows - first_matching_h), probes


def _issued_period_product(
    source: SettledPow5Inlet,
    width: int,
    rows: int,
    modulus: int,
    *,
    max_opened_rows: int | None = None,
) -> tuple[MatrixEntries, int, int] | None:
    """Use a checked ordered return of the same source as the rational drive."""
    from number_compiler.arithmetic.fields.morphism_core import (
        binary_power_composition_count,
    )

    if source.cut == width == 4 and rows >= 16:
        from .mahler_cf_relative_cut4 import cut4_action

        if modulus not in (5, 25):
            matrix, joins = cut4_action(source.exponent, rows, modulus)
            return matrix, 0, joins
        # This is the endpoint matrix only.  A weighted prefix also depends
        # on the chronological position of each row and cannot use this
        # matrix-group identity to discard its weights.
        identity_rows = (60 if modulus == 5 else 300) * source.period
        remainder = rows % identity_rows
        if remainder == 0:
            return (1, 0, 0, 1), 0, 0
        inverse_rows = identity_rows - remainder
        if inverse_rows < remainder:
            from number_compiler.arithmetic.fields.ordered_matrix import (
                decimal_action_inverse,
            )

            matrix, joins = cut4_action(source.exponent + rows, inverse_rows, modulus)
            inverse = decimal_action_inverse(matrix, inverse_rows * width)
            matrix = cast("MatrixEntries", tuple(value % modulus for value in inverse))
        else:
            matrix, joins = cut4_action(source.exponent, remainder, modulus)
        return matrix, 0, joins

    if 5 <= source.cut <= 6:
        from .mahler_cf_alternate_inlet import alternate_inlet_product

        shifted = alternate_inlet_product(source, width, rows, modulus)
        if shifted is not None:
            matrix, joins = shifted
            return matrix, 0, joins

    if source.cut < 8 or modulus != 25:
        return None
    copies, tail = divmod(rows, source.period)
    acquired = source.period // 2
    joins_bound = binary_power_composition_count(copies) + bool(tail) + 4
    if (
        (copies < 2 and rows <= acquired)
        or 4 * joins_bound > (rows - acquired) * width
        or (max_opened_rows is not None and acquired > max_opened_rows)
    ):
        return None

    from number_compiler.arithmetic.fields.ordered_matrix import Matrix2

    from .mahler_pow5_digit_receiver import Pow5DigitReceiver

    complete, partial, lift_joins = Pow5DigitReceiver.settled_mod25_inlet(
        source, width, tail
    )
    result, power_joins = Matrix2(complete, modulus).power_with_work(copies)
    if tail:
        result = result.multiply(Matrix2(partial, modulus))
    return result.entries, acquired, lift_joins + power_joins + bool(tail)


def guarded_rotor_prefix(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    modulus: int,
    request: tuple[int, int, int, int, int],
    *,
    use_return: bool = False,
    max_opened_rows: int | None = None,
) -> RotorPrefix | None:
    """Use an exact finite matching drive, stopping at the first digit exit.

    The source issuer fixes 5**exponent. The phase is only an externally
    proposed reference and is admitted after comparing both physical ends.
    """
    initial, denominator, inner_cut, inner_width, span = validate_rotor(
        request, cut, width, rows
    )
    source = SettledPow5Inlet(exponent, cut)
    decimal = 10**inner_cut
    physical_start = source.decimal_cut(inner_cut)
    steps = span - 1
    physical_end = source.decimal_cut(inner_cut, steps)
    end_phase = initial * pow(5, steps, denominator) % denominator
    left = denominator * physical_start - decimal * initial
    right = denominator * physical_end - decimal * end_phase
    if left == 0:
        if right != 0:
            return None
    else:
        if right == 0 or (left < 0) != (right < 0):
            return None
        if 2 * steps >= abs(right).bit_length():
            return None
        if right != 5**steps * left:
            return None
    endpoint_digit = physical_end // 10 ** (inner_cut - inner_width)
    defect = denominator * endpoint_digit - 10**inner_width * end_phase

    first_exit, threshold_probes = (
        (rows, 0)
        if left == 0
        else _first_signed_exit(
            initial, end_phase, denominator, 10**inner_width, rows, defect
        )
    )

    # Admit the complete prefix + suffix acquisition before calling a
    # terminal. The old check charged every requested row even when the
    # authenticated cyclic prefix could be powered.
    prefix_budget = (
        None if max_opened_rows is None else max_opened_rows - (rows - first_exit)
    )
    if prefix_budget is not None and prefix_budget < 0:
        raise BlockContextBudgetExceeded("rotor suffix exceeds row budget")
    action = (
        _issued_period_product(
            source, width, first_exit, modulus, max_opened_rows=prefix_budget
        )
        if use_return
        else None
    )
    if action is None:
        if prefix_budget is not None and first_exit > prefix_budget:
            raise BlockContextBudgetExceeded("rotor prefix exceeds row budget")
        prefix = _zip_rows(
            source,
            width,
            first_exit,
            modulus,
            initial,
            denominator,
            inner_cut,
            inner_width,
        )
        opened_rows, joins = first_exit, 0
    else:
        prefix, opened_rows, joins = action
    metadata: dict[str, object] = {
        "initial_phase": [initial, denominator],
        "cut": inner_cut,
        "width": inner_width,
        "drive_rows": steps,
        "signed_defect": defect,
        "matched_rows": first_exit,
        "first_exit_exponent": exponent + first_exit if first_exit < rows else None,
        "prefix_matrix": [[prefix[0], prefix[1]], [prefix[2], prefix[3]]],
        "rotor_digits": first_exit * inner_width,
        "physical_digits": rows * width - first_exit * inner_width,
        "threshold_probes": threshold_probes,
    }
    return RotorPrefix(prefix, first_exit, opened_rows, joins, metadata)


def _zip_rows(
    source: SettledPow5Inlet,
    width: int,
    rows: int,
    modulus: int,
    initial: int,
    denominator: int,
    inner_cut: int,
    inner_width: int,
) -> MatrixEntries:
    state = source.unit
    mask = (1 << source.cut) - 1
    scale = 5**width
    discard = source.cut - width
    lower_width = inner_cut - inner_width - discard
    upper_width = width - inner_width - lower_width
    lower_place = 10**lower_width
    rotor_place = 10**inner_width
    upper_place = rotor_place * lower_place
    rotor = initial
    prefix: MatrixEntries = (1, 0, 0, 1)
    for _ in range(rows):
        digit = rotor_place * rotor // denominator
        physical = state * scale >> discard
        upper = physical // upper_place
        lower = physical % lower_place
        if upper_width:
            prefix = append_decimal_value(upper, 10 ** (upper_width - 1), prefix)
        prefix = append_decimal_value(digit, 10 ** (inner_width - 1), prefix)
        if lower_width:
            prefix = append_decimal_value(lower, 10 ** (lower_width - 1), prefix)
        prefix = cast("MatrixEntries", tuple(value % modulus for value in prefix))
        state = 5 * state & mask
        rotor = 5 * rotor % denominator
    return prefix
