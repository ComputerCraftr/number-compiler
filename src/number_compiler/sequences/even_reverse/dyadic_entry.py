"""Optional carry-free prefix for an authenticated dyadic geometric radix.

The action is an exact finite scalar prefix, not a period or orbit certificate.
"""

from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    rule90_source_window,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse.core import bounded_product

_SCRATCH_NODES = 32


def try_dyadic_entry(
    radix: int, index: int, max_bits: int, max_scratch_nodes: int
) -> int | None:
    """Return the exact seed-one prefix only after authenticating the source."""
    if any(
        type(value) is not int or value < 0
        for value in (radix, index, max_bits, max_scratch_nodes)
    ):
        raise ValueError("invalid dyadic entry request")
    width = radix.bit_length()
    if radix % 2 or width % 2 or width < 8 or max_scratch_nodes < _SCRATCH_NODES:
        return None
    m = width // 2
    if m & (m - 1) or not 1 <= index <= 2 * m:
        return None
    # Authentication forms 4^m, one bit wider than the supplied radix.
    # If the query cannot fund that temporary, keep the existing exact path.
    if width + 1 > max_bits:
        return None
    from number_compiler.resources.ledger import ResourceLedger

    ledger = ResourceLedger(max_nodes=max_scratch_nodes)
    owner = ledger.register("dyadic-even-entry", "bounded_source_window")
    try:
        ledger.reserve(owner, nodes=_SCRATCH_NODES)
    except BudgetExhausted:
        return None
    try:
        q = radix >> 1
        face = MaskedFace(m - 1)
        low = rule90_source_window(face, 0, 8, max_bits=8)
        expected_low = sum(digit << bit for bit, digit in enumerate(low))
        if q & 255 != expected_low:
            return None
        if bounded_product(3, q, 1, max_bits) != 1 << width:
            return None
        if index + 1 > max_bits:
            raise BudgetExhausted("state bit budget exceeded")
        return 1 << index
    finally:
        ledger.release(owner, nodes=_SCRATCH_NODES)
