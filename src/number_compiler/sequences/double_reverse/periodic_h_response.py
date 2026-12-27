"""Checked bounded-period H response on a zero-padded finite source."""

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse


def periodic_response(
    significant: bytes, prefix: int, pairs: int, radix: int, multiplier: int
) -> tuple[bytes | None, int, int]:
    """Verify the ordered boundary and every cell of a period up to four."""
    length = len(significant)
    if length < 2 or not 0 < pairs < length or prefix <= pairs:
        return None, 0, 0
    scans = 0
    period = 0
    for candidate in range(2, min(4, length) + 1):
        scans += length - candidate
        if significant[candidate:] == significant[:-candidate]:
            period = candidate
            break
    if not period:
        return None, scans, 0
    action = OrderedRadixResponse(radix, multiplier)
    motif = significant[:period]
    # Two leading zeros expose both seams. The two wrapped digits then
    # complete exactly one cycle of interior triples, starting at phase one.
    window = bytes(2) + motif + motif[:2]
    checks = period + 2
    if bytes(action.open_window(window)) != window[1:-1]:
        return None, scans, checks
    return bytes(prefix - pairs) + significant[: length - pairs], scans, checks


def bounded_motif_response(
    significant: bytes, prefix: int, pairs: int, radix: int, multiplier: int
) -> bytes | None:
    """Read the independently verified bounded-period response."""
    return periodic_response(significant, prefix, pairs, radix, multiplier)[0]


def stationary_response(
    significant: bytes, prefix: int, pairs: int, radix: int, multiplier: int
) -> tuple[bytes | None, int]:
    """Check every finite ordered cell, with no periodicity assumption."""
    length = len(significant)
    if length < 2 or not 0 < pairs < length or prefix <= pairs:
        return None, 0
    window = bytes(2) + significant
    action = OrderedRadixResponse(radix, multiplier)
    if bytes(action.open_window(window)) != window[1:-1]:
        return None, length
    return bytes(prefix - pairs) + significant[:-pairs], length
