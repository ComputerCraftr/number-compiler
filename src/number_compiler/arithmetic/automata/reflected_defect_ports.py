"""Directed carry action for a defect edge in a stationary reflected strip.

One symbol is an LSD-first pair encoded as low + 10 * high.  A source
owner must separately establish the strip's stationarity, physical alignment,
and causal halo before using these finite actions in a physical query.
"""

from __future__ import annotations

from number_compiler.arithmetic.automata.symmetry_powering import (
    FiniteKernel,
    OrientedFiniteActionArena,
)
from number_compiler.arithmetic.contracts.input_validation import require_integer


def _radix_quotient(multiplier: int) -> int:
    multiplier = require_integer(multiplier, "reflected multiplier")
    if multiplier not in (2, 5):
        raise ValueError("defect port requires multiplier 2 or 5")
    return 10 // multiplier


def pair_port(multiplier: int, cell: int) -> int:
    """Return the complete ten-state right port of one physical digit pair."""
    q = _radix_quotient(multiplier)
    cell = require_integer(cell, "reflected digit pair", 0, 99)
    low, high = cell % 10, cell // 10
    middle = multiplier * (low % q) + high // q
    return (low // q) * q + middle % q


def edge_pair(multiplier: int, cell: int, inlet: int) -> int:
    """Apply the pair response to its authenticated inlet port."""
    q = _radix_quotient(multiplier)
    cell = require_integer(cell, "reflected digit pair", 0, 99)
    inlet = require_integer(inlet, "reflected inlet port", 0, 9)
    low, high = cell % 10, cell // 10
    middle = multiplier * (low % q) + high // q
    upper = multiplier * (high % q) + inlet // q
    return (
        multiplier * (upper % q)
        + middle // q
        + 10 * (multiplier * (inlet % q) + upper // q)
    )


def stationary_defect_arena(multiplier: int) -> OrientedFiniteActionArena:
    """Issue the ten-state action alphabet in the shared finite-action arena.

    Compose leaves in source scan order.  The reverse-oriented action handles
    the opposite traversal without erasing direction from the action identity.
    """
    _radix_quotient(multiplier)

    def advance(port: int, cell: int) -> int:
        return pair_port(multiplier, edge_pair(multiplier, cell, port))

    kernel = FiniteKernel(10, 100, advance, name=f"reflected-defect-port-{multiplier}")
    return OrientedFiniteActionArena(kernel)
