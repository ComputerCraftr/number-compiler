"""Bounded modular ordered products for fixed decimal suffix bands of powers of five."""

from __future__ import annotations

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import antihydra as _keys

_MAX_DIGIT_WORK = 4096
_MAX_COORDINATE_BITS = 4096


def temporal_band(
    exponent: int,
    cut: int,
    width: int,
    rows: int,
    modulus: int,
    *,
    ledger: ResourceLedger,
    max_observer_terms: int,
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
    }
    opened_rows = 0
    digit_work = 0
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-temporal-band")
    with scratch.scope():
        scratch.require_bits(
            4 * (exponent.bit_length() + rows.bit_length() + 16 * cut + 128)
        )
        period = 1 << (cut - 2)
        identity_period = (60 if modulus == 5 else 300) * period
        remainder = rows % identity_period
        if remainder == 0:
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_IDENTITY_HITS)
            matrix = (1, 0, 0, 1)
        else:
            inverse = remainder > identity_period // 2
            opened_rows = identity_period - remainder if inverse else remainder
            digit_work = opened_rows * width
            if digit_work > min(_MAX_DIGIT_WORK, max_observer_terms):
                return {
                    "status": "unavailable",
                    "reason": "temporal remainder exceeds the bounded work budget",
                    **packet,
                    "work": {"rows": 0, "digits": 0, "matrix_joins": 0},
                }
            start = exponent + (remainder % period if inverse else 0)
            radix = 10**cut
            residue = pow(5, start, radix)
            discard = 10 ** (cut - width)
            first_place = 10 ** (width - 1)
            a, b, c, d = 1, 0, 0, 1
            for _ in range(opened_rows):
                value = residue // discard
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
                residue = residue * 5 % radix
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_ROWS, opened_rows)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_OPENED_DIGITS, digit_work)
            ledger.bump(_keys.MAHLER_CF_TEMPORAL_MATRIX_JOINS, digit_work)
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
            else:
                matrix = (a, b, c, d)
    a, b, c, d = matrix
    return {
        "status": "available",
        **packet,
        "coefficient_count": rows * width,
        "matrix": ((a, b), (c, d)),
        "work": {"rows": opened_rows, "digits": digit_work, "matrix_joins": digit_work},
    }
