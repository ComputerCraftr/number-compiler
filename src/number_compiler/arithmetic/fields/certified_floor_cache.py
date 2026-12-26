"""Reuse a successful exact source floor while replaying its logical cost."""

from collections.abc import Callable


def cached_certified_floor(
    entries: dict[int, tuple[int, int]],
    digits: int,
    charge: Callable[[int], None],
    issue: Callable[[Callable[[int], None]], int],
) -> int:
    """Retain only successful floor results and their complete positive charge."""
    entry = entries.get(digits)
    if entry is not None:
        value, cost = entry
        charge(cost)
        return value
    total = 0

    def metered(units: int) -> None:
        nonlocal total
        charge(units)
        total += units

    value = issue(metered)
    entries[digits] = value, total
    return value
