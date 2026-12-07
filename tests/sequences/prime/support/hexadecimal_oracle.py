"""Independent physical hexadecimal carry and ordered matrix oracles."""

from collections import Counter
from collections.abc import Iterator
from itertools import count
from math import isqrt

_DIGITS = "0123456789abcdef"
_SWAP = str.maketrans("1b", "b1")


def literal_hex_products(prime: int, histogram: tuple[int, ...]) -> tuple[str, str]:
    word = "".join(
        digit * copies for digit, copies in zip(_DIGITS[1:], histogram[1:], strict=True)
    )
    return format(prime * int(word, 16), "x"), format(
        prime * int(word.translate(_SWAP), 16), "x"
    )


def literal_hex_rows() -> Iterator[tuple[int, tuple[int, ...], tuple[str, str]]]:
    value = 2
    for prime in count(7, 2):
        if any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
            continue
        counts = Counter(format(value, "x"))
        histogram = tuple(counts[digit] for digit in _DIGITS)
        products = literal_hex_products(prime, histogram)
        value = int(products[1], 16)
        yield prime, histogram, products


def literal_hex_matrix(word: str, modulus: int) -> tuple[int, int, int, int]:
    product = (1, 0, 0, 1)
    for symbol in word:
        digit = int(symbol, 16)
        a, b, c, d = product
        product = ((a * digit + b) % modulus, a, (c * digit + d) % modulus, c)
    return product
