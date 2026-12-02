"""Finite context orbits for repeated SLP transduction."""

from collections.abc import Callable, Sequence


def context_orbit(
    action: Callable[[int, int], int | None], child: int, start: int, count: int
) -> tuple[list[int], int, int]:
    """Return the demanded prefix and its exact finite-state cycle.

    A transition after the final requested copy is not needed. A missing
    transition before another copy is required fails closed.
    """
    seen: dict[int, int] = {}
    states: list[int] = []
    state = start
    try:
        while state not in seen and len(states) < count:
            seen[state] = len(states)
            states.append(state)
            if len(states) == count:
                orbit = states
                states = []
                return orbit, len(orbit), 1
            successor = action(child, state)
            if successor is None:
                raise ValueError("context reject in repeat")
            state = successor
        mu = seen[state]
        period = len(states) - mu
        orbit = states
        states = []
        return orbit, mu, period
    finally:
        seen.clear()
        states.clear()


def orbit_at(states: Sequence[int], mu: int, period: int, index: int) -> int:
    """Read one state in the transient or its periodic continuation."""
    if index < mu:
        return states[index]
    return states[mu + (index - mu) % period]
