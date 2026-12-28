"""Construct a decimal source with an authenticated zero H fringe."""


def five_zero_fringe_seed() -> tuple[int, tuple[int, ...]]:
    """Return a canonical seed issuing a one-zero fringe and a 130-cell core."""
    cells = (0,) + (15, 84) * 65 + (50,)
    inlet = tuple(digit for cell in cells for digit in (cell % 10, cell // 10))
    digits = tuple(
        2 * (inlet[index] % 5) + inlet[index + 1] // 5
        for index in range(len(inlet) - 1)
    )
    return int("".join(map(str, reversed(digits)))), cells
