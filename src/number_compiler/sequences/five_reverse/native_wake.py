"""Optional bounded native reader for an already acquired physical source."""

from __future__ import annotations

import os

from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple
from number_compiler.kernels import reflected_multiply_module

from .padded_edge import FIVE_PADDED_EDGE, FIVE_PADDED_EDGE_PHASES, FIVE_PADDED_WAKE


def native_wake_query(
    digits: bytes, pairs: int, start: int, count: int
) -> tuple[int, bytes | None, int] | None:
    """Return a checked mover and proposed band, or decline before the call."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE") != "1"
        or not 1 <= pairs <= 2048
        or not 1 <= count <= len(digits) <= 4096
        or not 0 <= start <= 4096
    ):
        return None
    call = getattr(reflected_multiply_module(), "five_wake_query", None)
    if not callable(call):
        return None
    raw: object = call(
        digits,
        FIVE_PADDED_EDGE,
        FIVE_PADDED_EDGE_PHASES[pairs % len(FIVE_PADDED_EDGE_PHASES)],
        FIVE_PADDED_WAKE,
        pairs,
        start,
        count,
    )
    if not is_exact_object_tuple(raw) or len(raw) != 3:
        raise ValueError("invalid native five wake packet")
    mover, band, visits = raw
    if (
        type(mover) is not int
        or not len(FIVE_PADDED_EDGE) <= mover < len(digits)
        or type(visits) is not int
        or visits != len(digits)
        or (
            band is not None
            and (
                type(band) is not bytes
                or len(band) != count
                or any(digit > 9 for digit in band)
                or mover - len(FIVE_PADDED_EDGE) < 2 * pairs + 1
            )
        )
    ):
        raise ValueError("invalid native five wake packet")
    return mover, band, visits
