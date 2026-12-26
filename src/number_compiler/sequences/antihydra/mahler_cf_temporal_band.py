"""Bounded modular ordered products for fixed decimal suffix bands of powers of five."""

from __future__ import annotations

from os import environ
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.dyadic_unit_phase import (
    known_exponent_unit_suffix,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import antihydra as _keys

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries

MAX_DIGIT_WORK = 4096
_MAX_COORDINATE_BITS = 4096


def fold_temporal_rows(
    start: int, cut: int, width: int, modulus: int, rows: int, prefix_rows: int
) -> tuple[MatrixEntries, MatrixEntries]:
    # At a settled cut, 5**n / 10**d = 5**(n-d) / 2**d,
    # where d is the discarded lower width. The remaining dyadic phase
    # retains the exact fractional inlet while the source advances.
    radix = 1 << cut
    residue = known_exponent_unit_suffix(5, start - cut, cut, max_bits=cut)
    scale = 5**width
    discard = 1 << (cut - width)
    first_place = 10 ** (width - 1)
    prefix = (1, 0, 0, 1)
    a, b, c, d = prefix
    # Snapshot the requested prefix while building the one full period.
    for count in (prefix_rows, rows - prefix_rows):
        prefix = (a, b, c, d)
        for _ in range(count):
            value = residue * scale // discard
            place = first_place
            while place:
                digit, value = divmod(value, place)
                coefficient = digit + 1
                a, b, c, d = (
                    (a * coefficient + b) % modulus,
                    a,
                    (c * coefficient + d) % modulus,
                    c,
                )
                place //= 10
            residue = residue * 5 & (radix - 1)
    return (a, b, c, d), prefix


def _admit_period(
    scratch: RunArithmeticWorkspace,
    scratch_bits: int,
    copies: int,
    tail_rows: int,
    saved_digits: int,
) -> bool:
    from number_compiler.arithmetic.fields.morphism_core import (
        binary_power_composition_count,
    )

    # A matrix join costs more than a single digit step. Require savings
    # before reserving space for the simultaneous period and power entries.
    joins = binary_power_composition_count(copies) + bool(tail_rows)
    if 4 * joins > saved_digits:
        return False
    try:
        scratch.require_bits(scratch_bits + 512)
    except BlockContextBudgetExceeded:
        return False
    return True


def temporal_band(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    modulus: int,
    *,
    ledger: ResourceLedger,
    max_observer_terms: int,
    rotor: tuple[int, ...] | None = None,
) -> dict[str, object]:
    """Return an exact modular action or refuse before opening source rows.

    The source row at clock n consists of the most significant ``width``
    digits of the zero-filled ``cut``-digit residue of 5**n.  Row actions
    multiply in chronological order and digits in most-significant-first order.
    """
    if type(ledger) is not ResourceLedger:
        raise TypeError("continued-fraction projection requires its query ledger")
    require_integer(cut, "decimal cut", 4, 18)
    require_integer(width, "band width", 1, cut)
    require_integer(exponent, "source exponent", cut)
    require_integer(rows, "band rows", 0)
    require_integer(max_observer_terms, "observer work budget", 0)
    if modulus not in (5, 25) or type(modulus) is not int:
        raise ValueError("temporal CF band requires modulus 5 or 25")
    if max(exponent.bit_length(), rows.bit_length()) > _MAX_COORDINATE_BITS:
        raise ValueError("temporal CF coordinates exceed the bit budget")

    packet: dict[str, object] = {
        "source_law": "decimal-powers-of-five",
        "clock_unit": "power-of-five-exponent",
        "exponent": exponent,
        "cut": cut,
        "width": width,
        "rows": rows,
        "modulus": modulus,
        "orientation": "msd-first-right-product",
        "authority_scope": "fixed-width-padded-temporal-band-modular",
        "work_schema_version": 3,
    }
    opened_rows = 0
    digit_work = 0
    matrix_joins = 0
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-temporal-band")
    with scratch.scope():
        scratch_bits = 4 * (exponent.bit_length() + rows.bit_length() + 16 * cut + 128)
        scratch.require_bits(scratch_bits)
        if rotor is not None:
            from number_compiler.arithmetic.fields.ordered_matrix import (
                multiply_entries,
            )
            from number_compiler.sequences.antihydra.mahler_cf_rational_rotor import (
                guarded_rotor_prefix,
                validate_rotor,
            )

            initial, denominator, inner_cut, inner_width, span = validate_rotor(
                rotor, cut, width, rows
            )
            digit_work = rows * width
            if environ.get(
                "NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT"
            ) != "1" and digit_work > min(MAX_DIGIT_WORK, max_observer_terms):
                return {
                    "status": "unavailable",
                    "reason": "temporal remainder exceeds the bounded work budget",
                    **packet,
                    "work": {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    },
                }
            scratch.require_bits(
                scratch_bits + 16 * (denominator.bit_length() + cut + 128)
            )
            use_return = environ.get("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT") == "1"
            if use_return:
                try:
                    scratch.require_bits(
                        scratch_bits
                        + 16 * (denominator.bit_length() + cut + 128)
                        + 1024
                    )
                except BlockContextBudgetExceeded:
                    use_return = False
            try:
                issued = guarded_rotor_prefix(
                    exponent,
                    cut,
                    width,
                    rows,
                    modulus,
                    (initial, denominator, inner_cut, inner_width, span),
                    use_return=use_return,
                    max_opened_rows=min(MAX_DIGIT_WORK, max_observer_terms) // width,
                )
            except BlockContextBudgetExceeded:
                return {
                    "status": "unavailable",
                    "reason": "temporal remainder exceeds the bounded work budget",
                    **packet,
                    "work": {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    },
                }
            if issued is None:
                return {
                    "status": "unavailable",
                    "reason": "rotor drive does not match the physical source",
                    **packet,
                    "work": {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    },
                }
            matrix = issued.matrix
            matched_rows = issued.matched_rows
            rotor_work = issued.report
            matrix_joins = issued.matrix_joins
            opened_rows = issued.opened_rows + rows - matched_rows
            if matched_rows < rows:
                tail, _ = fold_temporal_rows(
                    exponent + matched_rows, cut, width, modulus, rows - matched_rows, 0
                )
                x, y, z, w = multiply_entries(matrix, tail)
                matrix = (x % modulus, y % modulus, z % modulus, w % modulus)
                matrix_joins += 1
            rotor_work["matrix_joins"] = matrix_joins
            a, b, c, d = matrix
            opened_digits = opened_rows * width
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_ROWS, opened_rows)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_DIGITS, opened_digits)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_DIGIT_FOLDS, opened_digits)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_MATRIX_JOINS, matrix_joins)
            return {
                "status": "available",
                **packet,
                "coefficient_count": digit_work,
                "matrix": ((a, b), (c, d)),
                "rotor": rotor_work,
                "work": {
                    "rows": opened_rows,
                    "digits": opened_digits,
                    "digit_folds": opened_digits,
                    "matrix_joins": matrix_joins,
                },
            }
        # The four-place source has a checked two-bit inlet and exact
        # ordered row actions. Keep short requests on the receiving path.
        if (
            cut == width == 4
            and rows >= (4 if modulus == 5 else 16)
            and rows % ((60 if modulus == 5 else 300) * 4) != 0
        ):
            from number_compiler.arithmetic.fields.morphism_core import (
                binary_power_composition_count,
            )

            period = 2 if modulus == 5 else 4
            copies, tail_rows = divmod(rows, period)
            bound = period + binary_power_composition_count(copies) + bool(tail_rows)
            if 4 * bound <= min(MAX_DIGIT_WORK, max_observer_terms):
                try:
                    scratch.require_bits(scratch_bits + 1024)
                except BlockContextBudgetExceeded:
                    pass
                else:
                    from number_compiler.sequences.antihydra.mahler_cf_relative_cut4 import (
                        cut4_action,
                    )

                    matrix, matrix_joins = cut4_action(exponent, rows, modulus)
                    ledger.bump(_keys.MAHLER_CF_TEMPORAL_MATRIX_JOINS, matrix_joins)
                    a, b, c, d = matrix
                    return {
                        "status": "available",
                        **packet,
                        "coefficient_count": rows * width,
                        "matrix": ((a, b), (c, d)),
                        "work": {
                            "rows": 0,
                            "digits": 0,
                            "digit_folds": 0,
                            "matrix_joins": matrix_joins,
                        },
                    }
        full_period = 1 << (cut - 2)
        period = full_period // 2 if modulus == 5 else full_period
        # Keep the already certified full-period identity and inverse span.
        # Mod five the half-sheet leading flip is invisible. Its half
        # period has even length, so its ordered action lies in SL2(F5).
        # The group exponent 60 applies to that actual source period.
        # Modulo 5 the complete mod-25 monodromy reduces to C**2, where
        # C is the half-period product in SL2(F5). C**60=I, hence the
        # full monodromy to the 30th power lies in I+5 M2(Z/25).
        # That kernel has exponent five. No half-sheet acquisition is
        # required to certify the universal 150-wrap identity.
        identity_period = 60 * period if modulus == 5 else 150 * full_period
        remainder = rows % identity_period
        if remainder == 0:
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_IDENTITY_HITS)
            matrix = (1, 0, 0, 1)
        else:
            inverse = remainder > identity_period // 2
            opened_rows = identity_period - remainder if inverse else remainder
            copies, tail_rows = divmod(opened_rows, period)
            digit_limit = min(MAX_DIGIT_WORK, max_observer_terms)
            use_half_sheet = (
                modulus == 25
                and cut >= 8
                and environ.get("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1") == "1"
            )
            acquisition_rows = period // 2 if use_half_sheet else period
            use_period = (
                (
                    copies >= 2
                    or (
                        use_half_sheet
                        and (opened_rows - acquisition_rows) * width >= 16
                    )
                )
                and acquisition_rows * width <= digit_limit
                and _admit_period(
                    scratch,
                    scratch_bits,
                    copies,
                    tail_rows,
                    (opened_rows - acquisition_rows) * width,
                )
            )
            start = exponent + (remainder % full_period if inverse else 0)
            # Select a short source-issued rotor before opening the old row
            # fold. Large uncovered periods remain subject to the same cap.
            selected_rotor = None
            if (
                environ.get("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_ROTOR") == "1"
                and not use_period
                and opened_rows > 2
                and digit_limit >= width
            ):
                from .mahler_cf_dyadic_inlet import SettledPow5Inlet
                from .mahler_cf_rational_rotor import select_whole_band_rotor

                candidate = select_whole_band_rotor(
                    SettledPow5Inlet(start, cut), width, opened_rows
                )
                if candidate is not None:
                    cost = (
                        candidate.period + opened_rows - candidate.matched_rows
                    ) * width
                    if cost <= digit_limit:
                        selected_rotor = candidate
            if use_period:
                opened_rows = period
            digit_work = (acquisition_rows if use_period else opened_rows) * width
            if selected_rotor is not None:
                digit_work = (
                    selected_rotor.period + opened_rows - selected_rotor.matched_rows
                ) * width
            if digit_work > digit_limit:
                return {
                    "status": "unavailable",
                    "reason": "temporal remainder exceeds the bounded work budget",
                    **packet,
                    "work": {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    },
                }
            if selected_rotor is not None:
                from number_compiler.arithmetic.fields.ordered_matrix import Matrix2

                from .mahler_cf_rational_rotor import fold_whole_band_rotor

                matrix, matrix_joins = fold_whole_band_rotor(selected_rotor, modulus)
                suffix_rows = opened_rows - selected_rotor.matched_rows
                if suffix_rows:
                    suffix, _ = fold_temporal_rows(
                        start + selected_rotor.matched_rows,
                        cut,
                        width,
                        modulus,
                        suffix_rows,
                        0,
                    )
                    matrix = (
                        Matrix2(matrix, modulus)
                        .multiply(Matrix2(suffix, modulus))
                        .entries
                    )
                    matrix_joins += 1
                opened_rows = selected_rotor.period + suffix_rows
                ledger.bump(_keys.MAHLER_CF_TEMPORAL_DYADIC_ROWS, opened_rows)
            elif use_period and use_half_sheet:
                # A settled half-period preserves every lower digit and
                # changes the leading digit by five. The source contracts
                # those signed changes through the ordered prefix action.
                from number_compiler.sequences.antihydra.mahler_pow5_digit_receiver import (
                    Pow5DigitReceiver,
                )

                matrix, tail, lift_joins = Pow5DigitReceiver.settled_mod25_period(
                    start, cut, width, tail_rows
                )
                opened_rows //= 2
                digit_work = opened_rows * width
                matrix_joins += lift_joins
                ledger.bump(_keys.MAHLER_CF_TEMPORAL_DYADIC_ROWS, opened_rows)
            else:
                matrix, tail = fold_temporal_rows(
                    start,
                    cut,
                    width,
                    modulus,
                    opened_rows,
                    tail_rows if use_period else 0,
                )
                ledger.bump(_keys.MAHLER_CF_TEMPORAL_DYADIC_ROWS, opened_rows)
            if use_period:
                from number_compiler.arithmetic.fields.ordered_matrix import Matrix2

                action, joins = Matrix2(matrix, modulus).power_with_work(copies)
                if tail_rows:
                    action = action.multiply(Matrix2(tail, modulus))
                    joins += 1
                matrix = action.entries
                matrix_joins += joins
            a, b, c, d = matrix
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_ROWS, opened_rows)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_DIGITS, digit_work)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_DIGIT_FOLDS, digit_work)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_MATRIX_JOINS, matrix_joins)
            if inverse:
                determinant = (a * d - b * c) % modulus
                if determinant not in (1, modulus - 1):
                    raise ArithmeticError("temporal CF suffix is not unimodular")
                sign = 1 if determinant == 1 else -1
                matrix = (
                    sign * d % modulus,
                    -sign * b % modulus,
                    -sign * c % modulus,
                    sign * a % modulus,
                )
                ledger.bump(_keys.MAHLER_CF_TEMPORAL_INVERSE_SUFFIXES)
    a, b, c, d = matrix
    return {
        "status": "available",
        **packet,
        "coefficient_count": rows * width,
        "matrix": ((a, b), (c, d)),
        "work": {
            "rows": opened_rows,
            "digits": digit_work,
            "digit_folds": digit_work,
            "matrix_joins": matrix_joins,
        },
    }
