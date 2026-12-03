"""Bounded offline closure for demanded 2rev10 decimal boundary observations.

The supplied roots must come from the same two consecutive source occurrences.
The closure checks every exterior decimal digit. It proves a finite transition
property of those supplied words, without authenticating their provenance or
issuing a production cache entry.
"""

from __future__ import annotations

from math import lcm

from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from number_compiler.sequences.double_reverse.reflected_boundary_return import (
    ReflectedBoundaryClosure as ReflectedBoundaryClosure,
)
from number_compiler.sequences.double_reverse.reflected_boundary_return import (
    close_reflected_boundary as close_reflected_boundary,
)
from number_compiler.sequences.double_reverse.reflected_boundary_return import (
    issued_boundary_roots as issued_boundary_roots,
)


def candidate_reflected_period(
    first: bytes, second: bytes, *, max_states: int, max_period: int
) -> int:
    """Find a candidate from two fixed-exterior lassos, bounded in size.

    The candidate describes these lassos. Use the full ten-way closure to
    decide whether it also describes every exterior continuation.
    """
    if (
        type(first) is not bytes
        or type(second) is not bytes
        or len(first) != len(second)
        or not first
        or not second
        or any(digit > 9 for digit in first + second)
        or type(max_states) is not int
        or max_states < 1
        or type(max_period) is not int
        or max_period < 1
    ):
        raise ValueError("invalid reflected period discovery request")
    periods: list[int] = []
    visited = 0
    for source in (first, second):
        seen: dict[bytes, int] = {}
        while source not in seen:
            if not source[0]:
                raise ValueError("reflected source violates the phase guard")
            if visited >= max_states:
                raise ValueError("reflected lasso state budget exceeded")
            seen[source] = len(seen)
            visited += 1
            quiet = int(source[0] < 5)
            successor = two_tick_aperture(source + b"\0", quiet, len(source))
            if not successor[0] or int(successor[0] < 5) != 1 - quiet:
                raise ValueError("reflected source violates the phase guard")
            source = successor
        periods.append(2 * (len(seen) - seen[source]))
    candidate = lcm(*periods)
    if candidate > max_period:
        raise ValueError("reflected candidate period budget exceeded")
    return candidate
