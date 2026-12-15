"""Bounded ordered modular products from the authenticated pow5 source."""

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    multiply_entries,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_source import Pow5CFSource


def complete_ordered_product(
    rows: int,
    modulus: int,
    *,
    ledger: ResourceLedger,
    max_observer_terms: int = 1_000_000,
) -> dict[str, object]:
    """Multiply complete rows 5^1 through 5^rows, in physical order.

    This bounded portable path charges every physical digit. It is not a
    successor-closed temporal action and makes no nonperiodic closure claim.
    """
    require_integer(rows, "complete rows", 0, 4096)
    require_integer(modulus, "matrix modulus", 2, 25)
    if modulus not in (5, 25):
        raise ValueError("complete product requires modulus 5 or 25")
    require_integer(max_observer_terms, "observer work", 0, 1_000_000)
    if type(ledger) is not ResourceLedger:
        raise TypeError("complete product requires a resource ledger")
    # 5^3 > 10^2, so this is a rigorous lower bound for source digits.
    if sum(1 + (2 * n) // 3 for n in range(1, rows + 1)) > max_observer_terms:
        raise BlockContextBudgetExceeded("complete product exceeds digit work budget")
    matrix: MatrixEntries = (1, 0, 0, 1)
    digits = 0
    with Pow5CFSource(ledger, shared_cache=False) as source:
        for exponent in range(1, rows + 1):
            row = source.next_row()
            if row.exponent != exponent:
                raise ValueError("continued-fraction source lost chronological order")
            width = row.width
            if digits + width > max_observer_terms:
                raise BlockContextBudgetExceeded(
                    "complete product exceeds digit work budget"
                )
            product = row.segment(0, width).entries
            a, b, c, d = multiply_entries(matrix, product)
            matrix = (a % modulus, b % modulus, c % modulus, d % modulus)
            digits += width
    return {
        "rows": rows,
        "modulus": modulus,
        "matrix": matrix,
        "coefficient_count": digits,
        "source_rows": rows,
        "terminal_dispatches": rows,
        "scope": "bounded exact ordered physical source rows",
    }
