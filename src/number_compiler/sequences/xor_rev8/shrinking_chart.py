"""Source-bound Boolean action across strictly shrinking xor2 rows."""

from __future__ import annotations

from number_compiler.resources.ledger import ResourceLedger

_CERTIFIED_TICKS = "xor_rev8_shrinking_chart_ticks"
_LINEAR_CELLS = "xor_rev8_shrinking_chart_linear_cells"
_BOUNDARY_CHECKS = "xor_rev8_shrinking_chart_boundary_checks"
_SOURCE_DIGITS = "xor_rev8_shrinking_chart_source_digits"
_TRIM_CHECKS = "xor_rev8_shrinking_chart_trim_checks"
_OUTPUT_BITS = "xor_rev8_shrinking_chart_output_bits"


def shrinking_chart_nodes(width: int) -> int:
    """Reserve two complete sets of source-linear bit masks."""
    return 6 * width * (4 + (3 * width + 63) // 64) + 64


def _read(mask: int, source: int) -> int:
    return (mask & source).bit_count() & 1


def admits_first_shrink(seed: int) -> bool:
    """Check the first physical high boundary before allocating the chart."""
    width = (seed.bit_length() + 2) // 3
    if width < 2 or seed & 4:
        return False
    high = seed >> (3 * (width - 1))
    next_low = (seed >> 3) & 7
    return high ^ ((2 * (seed & 7) + (next_low >= 4)) % 8) == 0


def issue_shrinking_chart(
    seed: int, target: int, ledger: ResourceLedger
) -> tuple[int, int] | None:
    """Check each shrinking boundary while composing source-linear actions.

    Only boundary coefficients are evaluated during composition. One physical
    value is recovered at the requested tick or at the first nonshrinking
    boundary. The checked action has no retained chronological rows.
    """
    width = (seed.bit_length() + 2) // 3
    if width < 2:
        return None
    a: list[int] = [1 << (3 * i) for i in range(width)]
    b: list[int] = [mask << 1 for mask in a]
    c: list[int] = [mask << 2 for mask in a]
    ledger.bump(_SOURCE_DIGITS, width)
    ticks = 0
    while width > 1 and ticks < target:
        # The next digit above the current physical width is the high bit
        # of the units digit. A nonzero top output prevents this contraction.
        overflow = _read(c[0], seed)
        high_a = _read(a[-1] ^ c[1], seed)
        high_b = _read(b[-1] ^ a[0], seed)
        high_c = _read(c[-1] ^ b[0], seed)
        ledger.bump(_BOUNDARY_CHECKS, 4)
        if overflow or high_a or high_b or high_c:
            break
        next_a = [a[i] ^ (c[width - i] if i else 0) for i in range(width - 1)]
        next_b = [b[i] ^ a[width - 1 - i] for i in range(width - 1)]
        next_c = [c[i] ^ b[width - 1 - i] for i in range(width - 1)]
        ledger.bump(_LINEAR_CELLS, 3 * (width - 1))
        a, b, c = next_a, next_b, next_c
        width -= 1
        ticks += 1
        ledger.bump(_CERTIFIED_TICKS)
        # Drop every high zero before the next reflection boundary.
        while width:
            ledger.bump(_TRIM_CHECKS)
            if _read(a[-1], seed) or _read(b[-1], seed) or _read(c[-1], seed):
                break
            a.pop()
            b.pop()
            c.pop()
            width -= 1
    if not ticks:
        return None
    value = 0
    for position, masks in enumerate(zip(a, b, c, strict=True)):
        for bit, mask in enumerate(masks):
            value |= _read(mask, seed) << (3 * position + bit)
    ledger.bump(_OUTPUT_BITS, 3 * width)
    return ticks, value
