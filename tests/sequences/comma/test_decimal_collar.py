"""Independent decimal read controls for signed collar normalization."""

from random import Random

import pytest

from number_compiler.sequences.comma.decimal_collar import DecimalCollar


@pytest.mark.parametrize(
    ("coefficient", "exponent", "correction"),
    (
        (1, 5, 3),
        (1, 5, -1),
        (1, 3, -999),
        (100, 5, -18),
        (100, 5, 0),
        (0, 4, 0),
        (0, 4, 1),
        (0, 4, 100),
        (5, 0, 0),
        (2, 9, 400001),
    ),
)
def test_decimal_collar_windows_match_integer(
    coefficient: int, exponent: int, correction: int
) -> None:
    collar = DecimalCollar.create(
        coefficient, exponent, correction, max_operand_bits=1000
    )
    assert collar is not None
    value = coefficient * 10**exponent + correction
    expected = tuple(int(char) for char in reversed(str(value)))
    assert collar.width == len(expected)
    assert tuple(collar.iter_digits()) == expected
    assert collar.decimal_bytes(max_digits=collar.width) == str(value).encode()
    for start in range(len(expected) + 3):
        digits = tuple((expected + (0,) * 32)[start : start + 16])
        assert collar.band(start, 16) == digits
        assert collar.packed16(start) == sum(
            digit << (4 * index) for index, digit in enumerate(digits)
        )


def test_random_signed_collars_and_all_seams() -> None:
    rng = Random(90210)
    for _ in range(1000):
        exponent = rng.randrange(1, 75)
        coefficient = rng.randrange(1, 10**8)
        correction = rng.randrange(-(10**exponent) + 1, 10**exponent)
        collar = DecimalCollar.create(
            coefficient, exponent, correction, max_operand_bits=1000
        )
        assert collar is not None
        expected = tuple(
            int(char) for char in reversed(str(coefficient * 10**exponent + correction))
        )
        assert tuple(collar.iter_digits()) == expected
        assert collar.decimal_bytes(max_digits=collar.width) == bytes(
            digit + 48 for digit in reversed(expected)
        )
        for start in (0, len(collar.low), exponent - 1, exponent, collar.width + 1):
            digits = (expected + (0,) * 32)[start : start + 16]
            assert collar.band(start, 16) == digits


def test_huge_uniform_run_has_no_endpoint() -> None:
    collar = DecimalCollar.create(3, 10**30, -2, max_operand_bits=64)
    assert collar is not None
    assert collar.width == 10**30 + 1
    assert collar.packed16(100) == 0x9999999999999999
    assert collar.band(10**30 - 1, 4) == (9, 2, 0, 0)
    with pytest.raises(ValueError, match="digit budget"):
        collar.decimal_bytes(max_digits=1000)
    stream = collar.iter_digits()
    assert tuple(next(stream) for _ in range(4)) == (8, 9, 9, 9)
    stream.close()


def test_invalid_collars_and_bit_budget_fail_closed() -> None:
    assert DecimalCollar.create(0, 3, -1, max_operand_bits=20) is None
    assert DecimalCollar.create(1, 3, 1000, max_operand_bits=20) is None
    assert DecimalCollar.create(1, 3, -1001, max_operand_bits=20) is None
    assert DecimalCollar.create(12345, 5, 1, max_operand_bits=4) is None
    with pytest.raises(ValueError):
        DecimalCollar.create(1, -1, 0, max_operand_bits=20)
    with pytest.raises(TypeError):
        DecimalCollar.create(1, 2, True, max_operand_bits=20)
