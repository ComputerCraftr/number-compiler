"""Finite Seed 196/97 transfer negatives; no infinite orbit conclusion."""

from collections import Counter

from devtools.verification.rail_scanner import MISSING, scan_rails_window

PAIRS = (
    (151, 157),
    (152, 158),
    (1619, 1625),
    (80, 86),
    (100, 106),
    (150, 156),
    (1618, 1624),
    (1620, 1626),
)


def deep_shift_screen(
    *, max_digit_ops: int, max_trace_bytes: int
) -> dict[tuple[int, int], int | None]:
    """Check shifts 0..1535; replay is expensive and explicitly budgeted."""
    start, period = 44000, 1536
    first = scan_rails_window(
        196,
        start,
        start + 2 * period - 2,
        tuple(a for a, _ in PAIRS),
        max_digit_ops=max_digit_ops,
        max_trace_bytes=max_trace_bytes,
    )
    second = scan_rails_window(
        97,
        start,
        start + period - 1,
        tuple(b for _, b in PAIRS),
        max_digit_ops=max_digit_ops,
        max_trace_bytes=max_trace_bytes,
    )
    result: dict[tuple[int, int], int | None] = {}
    for a, b in PAIRS:
        target, data = second.far[b], first.far[a]
        if MISSING in target or MISSING in data:
            raise ValueError("missing physical rail digit")
        shift = data.find(target)
        result[a, b] = None if shift < 0 else shift
    return result


def frequency_screen(
    *, max_digit_ops: int, max_trace_bytes: int
) -> dict[tuple[int, int], tuple[int, int]]:
    """Return the largest per-digit count in the two literal full periods."""
    start = 4500
    a = scan_rails_window(
        196,
        start,
        start + 767,
        (151, 152),
        max_digit_ops=max_digit_ops,
        max_trace_bytes=max_trace_bytes,
    )
    b = scan_rails_window(
        97,
        start,
        start + 767,
        (157, 158),
        max_digit_ops=max_digit_ops,
        max_trace_bytes=max_trace_bytes,
    )
    result: dict[tuple[int, int], tuple[int, int]] = {}
    for left, right, period in ((151, 157, 384), (152, 158, 768)):
        x, y = a.far[left][:period], b.far[right][:period]
        if MISSING in x or MISSING in y:
            raise ValueError("missing physical rail digit")
        result[left, right] = (max(Counter(x).values()), max(Counter(y).values()))
    return result
