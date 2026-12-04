"""Ordered cuts of the settled low-column action at a receiving inlet."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.morphism_core import (
    binary_power_composition_count,
)
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    decimal_action_inverse,
    multiply_entries,
)
from number_compiler.sequences.antihydra.mahler_cf_low_period import settled_interval

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries
    from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import (
        SettledPow5Inlet,
    )


def alternate_inlet_product(
    source: SettledPow5Inlet, width: int, rows: int, modulus: int
) -> tuple[MatrixEntries, int] | None:
    """Cancel the entering prefix of a source-bound cyclic word.

    Both cuts use the same phase-zero word of existing settled row actions.
    Their lengths can have any displacement, including across the wrap.
    """
    cut = source.cut
    if not 5 <= cut <= 6:
        return None
    period = source.period
    entering = (source.exponent - cut) % period
    turns, exiting = divmod(entering + rows, period)
    trailing = cut - width
    joins = binary_power_composition_count(turns) + bool(entering) + bool(exiting)
    setup_joins = period * (1 + bool(trailing))
    if turns < 2 or 4 * (setup_joins + joins) > rows * width:
        return None

    def join(left: MatrixEntries, right: MatrixEntries) -> MatrixEntries:
        a, b, c, d = multiply_entries(left, right)
        return a % modulus, b % modulus, c % modulus, d % modulus

    product: MatrixEntries = (1, 0, 0, 1)
    lower = upper = product
    for phase in range(period):
        if phase == entering:
            lower = product
        if phase == exiting:
            upper = product
        row = settled_interval(cut + phase, width, trailing)
        product = join(product, row)

    powered, power_joins = Matrix2(product, modulus).power_with_work(turns)
    result = powered.entries
    joins = setup_joins + power_joins
    if entering:
        result = join(decimal_action_inverse(lower, entering * width), result)
        joins += 1
    if exiting:
        result = join(result, upper)
        joins += 1
    return result, joins
