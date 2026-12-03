"""Source-issued ordered action for settled four-place powers of five."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.ordered_matrix import multiply_entries

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries


def cut4_action(exponent: int, rows: int, modulus: int) -> tuple[MatrixEntries, int]:
    """Project a guarded cut-four source in chronological, MSD-first order.

    The actual source is 625*(1+4*y), where y=(exponent-4) mod 4.
    Its relative inlet advances by 1, wrapping from 3 to 0. The suffix
    alternates between 625 and 125; no arbitrary source phase is admitted.
    """
    phase = (exponent - 4) % 4
    period = 2 if modulus == 5 else 4
    copies, tail_rows = divmod(rows, period)
    identity: MatrixEntries = (1, 0, 0, 1)
    product = identity
    tail = identity
    joins = 0

    def join(left: MatrixEntries, right: MatrixEntries) -> MatrixEntries:
        nonlocal joins
        joins += 1
        a, b, c, d = multiply_entries(left, right)
        return (a % modulus, b % modulus, c % modulus, d % modulus)

    count = period if copies else tail_rows
    for index in range(count):
        if index == tail_rows:
            tail = product
        coefficient = (5 * phase + 1) // 2 + 1
        top, right = (139, 22) if phase % 2 == 0 else (44, 7)
        # A(coefficient) times A(7 or 2) times A(3) times A(6).
        row: MatrixEntries = (
            (top * coefficient + 19) % modulus,
            (right * coefficient + 3) % modulus,
            top % modulus,
            right % modulus,
        )
        product = join(product, row)
        phase += 1 if phase < 3 else -3
    if tail_rows == count:
        tail = product
    if not copies:
        return product, joins
    base, result = product, identity
    while copies:
        if copies & 1:
            result = join(result, base)
        copies //= 2
        if copies:
            base = join(base, base)
    if tail_rows:
        result = join(result, tail)
    return result, joins
