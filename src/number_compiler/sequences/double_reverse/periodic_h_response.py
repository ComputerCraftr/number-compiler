"""Checked two-phase H response on a finite source with zero left padding."""

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse


def _stable_two_phase(radix: int, multiplier: int, first: int, second: int) -> bool:
    """Check the boundary and both ordered interior cells, not just a sum."""
    action = OrderedRadixResponse(radix, multiplier)
    return (
        action.open_window(bytes((0, 0, first)))[0] == 0
        and action.open_window(bytes((0, first, second)))[0] == first
        and action.open_window(bytes((second, first, second)))[0] == first
        and action.open_window(bytes((first, second, first)))[0] == second
    )


def two_phase_response(
    significant: bytes, prefix: int, pairs: int, radix: int, multiplier: int
) -> bytes | None:
    """Return the exact surviving row when a source-bound period composes.

    Each pair consumes one zero and one periodic source digit. Both the
    physical zero boundary and the ordered two-cell phase are checked.
    The caller authenticates the source and pays for this bounded check.
    """
    if (
        len(significant) < 2
        or not 0 < pairs < len(significant)
        or prefix <= pairs
        or significant[2:] != significant[:-2]
        or not _stable_two_phase(radix, multiplier, significant[0], significant[1])
    ):
        return None
    return bytes(prefix - pairs) + significant[: len(significant) - pairs]
