"""Decimal reflected H cell transition, compiled kernel and normalization."""

from collections.abc import Callable


def padded_h_cell(previous: int, current: int, multiplier: int) -> int:
    from .padded_h_port_events import h_stages

    divisor = 10 // multiplier
    before, first, second = h_stages(previous, current, multiplier)
    return (
        first // divisor
        + multiplier * (before % divisor)
        + 10 * (second // divisor + multiplier * (first % divisor))
    )


def padded_h_kernel(multiplier: int) -> Callable[[int, int], int]:
    """Compile the finite cell law from its two independent predecessor ports."""
    if type(multiplier) is not int or multiplier not in (2, 5):
        raise ValueError("reflected multiplier must be 2 or 5")
    divisor = 10 // multiplier
    incoming = bytes(previous // 10 // divisor for previous in range(100))
    offset = bytes(
        multiplier
        * (
            (multiplier * (previous // 10 % divisor) + previous % 10 // divisor)
            % divisor
        )
        for previous in range(100)
    )
    cells = bytearray()
    for current in range(100):
        low, high = current % 10, current // 10
        start = multiplier * (low % divisor)
        end = 10 * ((multiplier * (high % divisor) + low // divisor) // divisor)
        for carry in range(multiplier):
            first = start + carry
            cells.append(first // divisor + 10 * multiplier * (first % divisor) + end)
    contributions = bytes(cells)

    def transition(previous: int, current: int) -> int:
        return (
            offset[previous] + contributions[multiplier * current + incoming[previous]]
        )

    return transition


def normalize_h_cells(source: tuple[int, ...]) -> tuple[int, ...]:
    end = len(source)
    while end and source[end - 1] == 0:
        end -= 1
    if not end:
        return (0,)
    start = 0
    while source[start] == 0:
        start += 1
    if source[start] % 10:
        return source[start:end]
    # Dropping one low digit brings the next cell's low digit into this cell.
    # A last one-digit cell moves wholly into the preceding result.
    stop = end - int(source[end - 1] < 10)
    return tuple(
        source[i] // 10 + (10 * (source[i + 1] % 10) if i + 1 < end else 0)
        for i in range(start, stop)
    )
