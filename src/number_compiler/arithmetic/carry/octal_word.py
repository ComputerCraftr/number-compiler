"""Validated finite octal word responses from the shared native kernel."""

from collections.abc import Callable

OctalWordKernel = Callable[..., tuple[tuple[int, int, int], ...]]
OctalWordRow = tuple[tuple[int, ...], int, int]


def octal_word_response(
    kernel: OctalWordKernel,
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
) -> tuple[OctalWordRow, ...]:
    """Pack one ordered word and validate and decode every carry response."""
    width = len(source)
    if not 1 <= width <= 20 or len(reflected) != width or mode not in (2, 3, 93):
        raise ValueError("invalid native octal interval")
    if any(
        type(digit) is not int or not 0 <= digit < 8 for digit in source + reflected
    ):
        raise ValueError("invalid native octal digit")
    x = sum(digit << (3 * i) for i, digit in enumerate(source))
    y = sum(digit << (3 * i) for i, digit in enumerate(reflected))
    raw = kernel(x, y, width, mode)
    states = 27 if mode == 93 else mode
    if len(raw) != states:
        raise RuntimeError("invalid native octal action receipt")
    rows: list[OctalWordRow] = []
    for digits, outlet, extent in raw:
        if (
            type(digits) is not int
            or type(outlet) is not int
            or type(extent) is not int
            or not 0 <= digits < 1 << (3 * width)
            or not 0 <= outlet < states
            or extent != (digits.bit_length() + 2) // 3
        ):
            raise RuntimeError("invalid native octal action row")
        rows.append(
            (tuple((digits >> (3 * i)) & 7 for i in range(width)), outlet, extent)
        )
    return tuple(rows)
