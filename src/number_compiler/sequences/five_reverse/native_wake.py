"""Optional bounded native reader for an already acquired physical source."""

from __future__ import annotations

import os
from typing import cast

from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_edge import FIVE_PADDED_EDGE, FIVE_PADDED_EDGE_PHASES, FIVE_PADDED_WAKE


def native_wake_query(
    decimal: str, pairs: int, start: int, count: int, ledger: ResourceLedger
) -> tuple[bytes, int, tuple[int, ...] | None, int] | None:
    """Return a checked mover and proposed band, or decline before the call."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE") != "1"
        or not 1 <= pairs <= 2048
        or not 1 <= count <= len(decimal) <= 4096
        or not 0 <= start <= 4096
    ):
        return None
    call = getattr(reflected_multiply_module(), "five_wake_query", None)
    if not callable(call):
        return None
    boundary = len(decimal) - len(FIVE_PADDED_EDGE) - (2 * pairs + 1)
    if boundary < 1:
        return None
    ledger.bump(keys.REFLECTED_STRIP_WAKE_NATIVE_PRECHECK_DIGITS)
    if decimal[boundary] != "3":
        return None
    raw: object = call(
        decimal,
        FIVE_PADDED_EDGE,
        FIVE_PADDED_EDGE_PHASES[pairs % len(FIVE_PADDED_EDGE_PHASES)],
        FIVE_PADDED_WAKE,
        pairs,
        start,
        count,
    )
    if not is_exact_object_tuple(raw) or len(raw) != 4:
        raise ValueError("invalid native five wake packet")
    digits, mover, band, visits = raw
    if (
        type(digits) is not bytes
        or len(digits) != len(decimal)
        or digits[: len(FIVE_PADDED_EDGE)] != FIVE_PADDED_EDGE
        or digits[-1] != ord(decimal[0]) - ord("0")
        or type(mover) is not int
        or not len(FIVE_PADDED_EDGE) <= mover < len(decimal)
        or type(visits) is not int
        or visits != len(decimal)
        or (
            band is not None
            and (
                not is_exact_object_tuple(band)
                or len(band) != count
                or any(type(digit) is not int or not 0 <= digit <= 9 for digit in band)
                or mover - len(FIVE_PADDED_EDGE) < 2 * pairs + 1
            )
        )
    ):
        raise ValueError("invalid native five wake packet")
    return digits, mover, cast(tuple[int, ...] | None, band), visits
