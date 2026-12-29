"""Literal fixed-width rational reversal for bounded differential tests."""

from fractions import Fraction
from math import gcd, isqrt


def literal_physical_cut(
    source: Fraction, radix: int, multiplier: int, cut: int
) -> Fraction:
    """Reverse the integer and exactly ``cut`` fractional source digits."""
    whole = source.numerator // source.denominator
    width = 0
    while whole:
        whole //= radix
        width += 1
    value = source.numerator * radix**cut // source.denominator
    reversed_value = 0
    for _ in range(width + cut):
        value, digit = divmod(value, radix)
        reversed_value = radix * reversed_value + digit
    assert value == 0
    return Fraction(multiplier * reversed_value, radix**cut)


def literal_rational_cut(
    source: Fraction, radix: int, multiplier: int, cut: int, *, ticks: int = 2
) -> tuple[int, int, list[int]]:
    """Return both markers and the full Euclidean expansion of the cut."""
    assert ticks >= 1
    first = literal_physical_cut(source, radix, multiplier, cut)
    result = first
    for _ in range(ticks - 1):
        result = literal_physical_cut(result, radix, multiplier, cut)

    def marker_width(value: Fraction) -> int:
        whole = value.numerator // value.denominator
        width = 0
        while whole:
            whole //= radix
            width += 1
        return width

    numerator, denominator = result.numerator, result.denominator
    digits: list[int] = []
    while denominator:
        coefficient, remainder = divmod(numerator, denominator)
        digits.append(coefficient)
        numerator, denominator = denominator, remainder
    return marker_width(source), marker_width(first), digits


def _floor_root(value: int) -> int:
    low, high = 0, value + 1
    while low + 1 < high:
        middle = (low + high) // 2
        if middle * middle <= value:
            low = middle
        else:
            high = middle
    return low


def coprime_geometries() -> list[tuple[int, int]]:
    pairs = [
        (radix, multiplier)
        for radix in range(3, 17)
        for multiplier in range(2, radix)
        if gcd(radix, multiplier) == 1
    ]
    assert len(pairs) == 64
    return pairs


def literal_sqrt2_cut(
    radix: int, multiplier: int, cut: int
) -> tuple[Fraction, int, list[int]]:
    """Return the exact second value, first marker width and two CF digits."""
    scale = radix**cut
    root = _floor_root(2 * scale * scale)
    assert root * root < 2 * scale * scale < (root + 1) ** 2
    source = Fraction(root, scale)
    first = literal_physical_cut(source, radix, multiplier, cut)
    return _literal_second_cut(first, radix, multiplier, cut)


def literal_period_four_cut(
    radix: int, multiplier: int
) -> tuple[Fraction, int, list[int]]:
    """Read two periods of 0.(00MM), with M the largest digit in this radix."""
    source = Fraction(1, radix**2 + 1)
    # The reversed first cut is MM00 MM00. Its product has one whole
    # digit for every 2 <= multiplier < radix, independent of admission.
    first = literal_physical_cut(source, radix, multiplier, 8)
    assert first == multiplier * Fraction((radix**2 - 1) * (radix**4 + 1), radix**6)
    assert 1 <= first < radix
    return _literal_second_cut(first, radix, multiplier, 8)


def _literal_second_cut(
    first: Fraction, radix: int, multiplier: int, cut: int
) -> tuple[Fraction, int, list[int]]:
    assert first >= 1
    value = literal_physical_cut(first, radix, multiplier, cut)
    first_whole = first.numerator // first.denominator
    first_width = 0
    while first_whole:
        first_whole //= radix
        first_width += 1
    second = value
    expected: list[int] = []
    for _ in range(2):
        digit = value.numerator // value.denominator
        expected.append(digit)
        remainder = value - digit
        assert remainder
        value = 1 / remainder
    return second, first_width, expected


def enclosed_real_cut(
    kind: str, radix: int, multiplier: int, cut: int, offset: int = 0
) -> tuple[int, int, list[int]]:
    """Enclose each test constant independently before literal reversal."""
    scale = radix**cut
    if kind in ("pi", "e"):
        # Classical strict decimal enclosures, whose two endpoints are checked
        # to lie in the same selected radix cell before they are used.
        lower_numerator = 3141592653589793 if kind == "pi" else 2718281828459045
        lower = Fraction(lower_numerator, 10**15) + offset
        upper = Fraction(lower_numerator + 1, 10**15) + offset
        floor = (lower * scale).__floor__()
        assert floor == (upper * scale).__floor__()
    elif kind == "phi":
        root = isqrt(5 * scale * scale)
        floor = (scale + root) // 2
        assert (2 * floor - scale) ** 2 < 5 * scale * scale
        assert (2 * (floor + 1) - scale) ** 2 > 5 * scale * scale
    elif kind == "half-root":
        floor = isqrt(scale * scale // 2)
        assert 2 * floor * floor < scale * scale < 2 * (floor + 1) ** 2
    elif kind == "integer-root":
        floor = 2 * scale
    else:
        raise AssertionError(kind)
    return literal_rational_cut(Fraction(floor, scale), radix, multiplier, cut)
