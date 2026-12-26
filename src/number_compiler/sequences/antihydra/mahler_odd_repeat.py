"""Shared bounded repeated-prefix arithmetic, without source authority."""

from number_compiler.arithmetic.fields.two_adic import v2_nonzero


def repeated_prefix(word: list[int], period: int) -> bool:
    """Compare two complete consecutive prefix copies."""
    return (
        1 <= period <= 4
        and 2 * period <= len(word)
        and word[:period] == word[period : 2 * period]
    )


def repeat_capacity(extent: int, difference: int) -> int | None:
    """Return finite witnessed capacity, or None for zero difference."""
    if difference == 0:
        return None
    return (extent + v2_nonzero(difference) - 1) // extent
