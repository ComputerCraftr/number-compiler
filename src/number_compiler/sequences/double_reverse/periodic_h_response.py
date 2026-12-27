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
    checks = [
        action.open_window(bytes((0, 0, motif[0])))[0] == 0,
        action.open_window(bytes((0, motif[0], motif[1])))[0] == motif[0],
    ]
    checks.extend(
        action.open_window(
            bytes((motif[(i - 1) % period], motif[i], motif[(i + 1) % period]))
        )[0]
        == motif[i]
        for i in range(period)
    )
    if not all(checks):
        return None, scans, len(checks)
    return bytes(prefix - pairs) + significant[: length - pairs], scans, len(checks)


def bounded_motif_response(
    significant: bytes, prefix: int, pairs: int, radix: int, multiplier: int
) -> bytes | None:
    """Read the independently verified bounded-period response."""
    return periodic_response(significant, prefix, pairs, radix, multiplier)[0]
