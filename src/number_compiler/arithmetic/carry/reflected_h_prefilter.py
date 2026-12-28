"""Reject a nonperiodic 5rev10 inlet by a necessary bounded suffix condition.

This is a prefilter only. A positive result is not a periodicity certificate.
"""

from __future__ import annotations

_SUFFIX_DIGITS = 70
_SUFFIX_MODULUS = 10**_SUFFIX_DIGITS
_WINDOW_CELLS = 32


def may_have_small_period(seed: int, generation: int) -> bool:
    """Keep every possible 1..16 period with two fringe cells per side."""
    if (
        type(seed) is not int
        or seed < 0
        or type(generation) is not int
        or generation < 0
    ):
        raise ValueError("nonnegative integer source and generation required")
    # No suffix is authoritative unless the number certainly has 70 digits.
    if seed.bit_length() < 234:
        return True
    value = seed % _SUFFIX_MODULUS
    # The remainder is bounded to 70 digits, including any leading zeroes.
    # Convert this small value once rather than dividing it 70 times.
    zero = ord("0")
    digits = [
        digit - zero
        for digit in reversed(f"{value:0{_SUFFIX_DIGITS}d}".encode("ascii"))
    ]
    if generation % 2:
        # Source cells are MSD-first. The 70-digit suffix has either cell
        # alignment; skip at least two exterior cells in both alignments.
        windows = tuple(
            tuple(
                digits[offset + 2 * i + 1] + 10 * digits[offset + 2 * i]
                for i in range(_WINDOW_CELLS)
            )
            for offset in (4, 5)
        )
    else:
        # The even inlet is LSD-first; cell 2 starts at input digit 4.
        inlet = tuple(digits[i] // 2 + 5 * (digits[i - 1] % 2) for i in range(3, 69))
        windows = (
            tuple(
                inlet[1 + 2 * i] + 10 * inlet[2 + 2 * i] for i in range(_WINDOW_CELLS)
            ),
        )
    return any(
        all(window[i] == window[i - period] for i in range(period, _WINDOW_CELLS))
        for window in windows
        for period in range(1, 17)
    )
