"""Bounded ordered modular products from the authenticated pow5 source."""

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    append_decimal_digits,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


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
    # Each entry grows by at most a factor of 11 per digit. Keep one
    # bounded row and both sets of four entries live during the fold.
    owner = ledger.register("cf-complete-product", "observer-scratch")
    with (
        ledger.reservation(owner, nodes=128 + rows + 8 * ((4 * rows + 69) // 64)),
        Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source,
    ):
        for exponent in range(1, rows + 1):
            word = source.row_digits(exponent, max_bits=3 * exponent)
            if digits + len(word) > max_observer_terms:
                raise BlockContextBudgetExceeded(
                    "complete product exceeds digit work budget"
                )
            a, b, c, d = append_decimal_digits((x - 48 for x in word), matrix)
            matrix = (a % modulus, b % modulus, c % modulus, d % modulus)
            digits += len(word)
    return {
        "rows": rows,
        "modulus": modulus,
        "matrix": matrix,
        "coefficient_count": digits,
        "source_rows": rows,
        "terminal_dispatches": rows,
        "scope": "bounded exact ordered physical source rows",
    }
