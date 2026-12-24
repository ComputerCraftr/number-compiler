"""Native one-pair interior and port order against independent digit laws."""

from itertools import product
from random import Random

import pytest


def _oracle(a: int, b: int, c: int, base: int, multiplier: int) -> tuple[int, int]:
    divisor = base // multiplier
    before = multiplier * (b % divisor) + a // divisor
    after = multiplier * (c % divisor) + b // divisor
    digit = (multiplier * (before % divisor) + after // divisor) % base
    port = (
        (b // divisor * multiplier + after // divisor) * divisor + b % divisor
    ) * divisor + before % divisor
    return digit, port


@pytest.mark.validation
def test_open_pair_exact_windows_and_ordered_ports() -> None:
    native = pytest.importorskip("number_compiler.kernels._reflected_multiply")
    random = Random(516)
    for base, multiplier in ((6, 2), (6, 3), (10, 2), (10, 5), (14, 2)):
        for a, b, c in product(range(base), repeat=3):
            expected_one = _oracle(a, b, c, base, multiplier)
            assert native.open_even_h_pair(
                bytes((a, b, c)), base, multiplier, True
            ) == (
                bytes([expected_one[0]]),
                bytes([expected_one[1]]),
            )
        for width in (3, 4, 5, 6, 17, 128, 4098):
            window = bytes(random.randrange(base) for _ in range(width))
            expected_rows = [
                _oracle(a, b, c, base, multiplier)
                for a, b, c in zip(window, window[1:], window[2:], strict=False)
            ]
            digits, ports = native.open_even_h_pair(window, base, multiplier, True)
            assert digits == bytes(value for value, _ in expected_rows)
            assert ports == bytes(port for _, port in expected_rows)
            assert native.open_even_h_pair(window, base, multiplier, False) == (
                digits,
                b"",
            )


@pytest.mark.validation
@pytest.mark.parametrize(
    "source,base,multiplier,emit,error",
    [
        (b"", 6, 2, False, ValueError),
        (bytes([1, 2]), 6, 2, False, ValueError),
        (bytes(4099), 6, 2, False, ValueError),
        (bytes([1, 2, 6]), 6, 2, False, ValueError),
        (bytes([1, 2, 3]), 6, 4, False, ValueError),
        (bytes([1, 2, 3]), True, 2, False, TypeError),
        (bytes([1, 2, 3]), 6, 2, 1, TypeError),
    ],
)
def test_open_pair_refuses_invalid_windows(
    source: bytes, base: int, multiplier: int, emit: bool, error: type[Exception]
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reflected_multiply")
    with pytest.raises(error):
        native.open_even_h_pair(source, base, multiplier, emit)
