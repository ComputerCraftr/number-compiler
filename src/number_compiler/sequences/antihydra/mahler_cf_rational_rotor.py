"""Source-checked rational rotor for one bounded modular CF band."""

from __future__ import annotations

from math import gcd
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.fields.ordered_matrix import (
    append_decimal_value,
    multiply_entries,
)

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries


def _physical_residue(exponent: int, cut: int) -> int:
    phase = (exponent - cut) % (1 << max(0, cut - 2))
    return 5**cut * pow(5, phase, 1 << cut)


def validate_rotor(
    request: object, cut: int, width: int, rows: int
) -> tuple[int, int, int, int, int]:
    """Validate the reference phase and its physical placement once per inlet."""
    if (
        type(request) is not tuple
        or len(request) != 5
        or any(type(value) is not int for value in request)
    ):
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
    lower_scale = 5**lower_h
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
        return distance * 5**k >= scaled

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


def guarded_rotor_band(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    modulus: int,
    request: tuple[int, int, int, int, int],
) -> tuple[MatrixEntries, dict[str, object]] | None:
    """Use an exact finite matching drive, stopping at the first digit exit.

    The source issuer fixes 5**exponent. The phase is only an externally
    proposed reference and is admitted after comparing both physical ends.
    """
    initial, denominator, inner_cut, inner_width, span = validate_rotor(
        request, cut, width, rows
    )
    decimal = 10**inner_cut
    physical_start = _physical_residue(exponent, inner_cut)
    steps = span - 1
    physical_end = _physical_residue(exponent + steps, inner_cut)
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

    state = pow(5, (exponent - cut) % (1 << (cut - 2)), 1 << cut)
    mask = (1 << cut) - 1
    scale = 5**width
    discard = cut - width
    lower_width = inner_cut - inner_width - discard
    upper_width = width - inner_width - lower_width
    lower_place = 10**lower_width
    rotor_place = 10**inner_width
    upper_place = rotor_place * lower_place
    rotor = initial
    full: MatrixEntries = (1, 0, 0, 1)
    prefix_rows = 0
    for _ in range(first_exit):
        digit = rotor_place * rotor // denominator
        physical = state * scale >> discard
        upper = physical // upper_place
        lower = physical % lower_place
        if upper_width:
            full = append_decimal_value(upper, 10 ** (upper_width - 1), full)
        full = append_decimal_value(digit, 10 ** (inner_width - 1), full)
        if lower_width:
            full = append_decimal_value(lower, 10 ** (lower_width - 1), full)
        full = cast("MatrixEntries", tuple(value % modulus for value in full))
        state = 5 * state & mask
        rotor = 5 * rotor % denominator
        prefix_rows += 1

    prefix = full
    joins = 0
    if prefix_rows < rows:
        from number_compiler.sequences.antihydra.mahler_cf_temporal_band import (
            _fold_rows,
        )

        tail, _ = _fold_rows(
            exponent + prefix_rows, cut, width, modulus, rows - prefix_rows, 0
        )
        full = cast(
            "MatrixEntries",
            tuple(value % modulus for value in multiply_entries(prefix, tail)),
        )
        joins = 1
    metadata: dict[str, object] = {
        "initial_phase": [initial, denominator],
        "cut": inner_cut,
        "width": inner_width,
        "drive_rows": steps,
        "signed_defect": defect,
        "matched_rows": prefix_rows,
        "first_exit_exponent": exponent + prefix_rows if prefix_rows < rows else None,
        "prefix_matrix": [[prefix[0], prefix[1]], [prefix[2], prefix[3]]],
        "rotor_digits": prefix_rows * inner_width,
        "physical_digits": rows * width - prefix_rows * inner_width,
        "matrix_joins": joins,
        "threshold_probes": threshold_probes,
    }
    return full, metadata
