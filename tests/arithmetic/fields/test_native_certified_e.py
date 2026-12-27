"""Factorial enclosures preserve exact source and charge across radices."""

from fractions import Fraction
from math import factorial
from pathlib import Path

import pytest

from number_compiler.arithmetic.fields.certified_real import (
    EOffset,
    certified_scaled_floor,
)
from number_compiler.sequences.double_reverse.open_h_pair import real_source_work_bound
from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_e_enclosure_and_charge(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_certified_e.cpp"),
        tmp_path / "native_certified_e",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    rows = output.splitlines()
    assert len(rows) == 72
    lower = sum((Fraction(1, factorial(k)) for k in range(81)), Fraction())
    upper = lower + Fraction(1, 80 * factorial(80))
    for row in rows:
        (
            off_text,
            radix_text,
            width_text,
            accepted,
            cost_text,
            operations_text,
            divisions_text,
            chunks_text,
            stages_text,
            digits,
        ) = row.split()
        offset, radix, width = int(off_text), int(radix_text), int(width_text)
        assert accepted == "1"
        operations, divisions, chunks, stages = map(
            int, (operations_text, divisions_text, chunks_text, stages_text)
        )
        assert operations > 0 and divisions > 0 and chunks == 6 * divisions
        assert 2 <= stages <= 46
        assert chunks + 3 * operations + 12 * stages <= real_source_work_bound(
            0, radix, width
        )
        scale = radix**width
        value = (offset + 2) * scale + (int(digits, radix) if width else 0)
        low = (offset + lower) * scale
        high = (offset + upper) * scale
        assert (
            low.numerator // low.denominator
            == high.numerator // high.denominator
            == value
        )
        charged: list[int] = []
        assert (
            certified_scaled_floor(
                EOffset(offset), width, 4096, charged.append, radix=radix
            )
            == value
        )
        assert sum(charged) == int(cost_text)


def test_factorial_quotient_and_charge_model() -> None:
    overflowed = False
    for radix in (6, 8, 10, 14):
        for offset in (0, 120, 4095):
            for width in (0, 8, 16, 32):
                scale = radix**width
                cost = (
                    (radix - 1).bit_length() * width
                    + max(1, offset.bit_length())
                    + 1
                    + offset.bit_length()
                    + scale.bit_length()
                    + 1
                )
                n, fact, partial = 1, 1, 2
                while True:
                    cost += (
                        scale.bit_length()
                        + partial.bit_length()
                        + fact.bit_length()
                        + n.bit_length()
                    )
                    numerator = scale * partial
                    overflowed |= numerator.bit_length() > 192
                    whole, remainder = divmod(partial, fact)
                    assert whole == 2
                    for _ in range(width):
                        gap = fact - remainder
                        accumulated = 0
                        digit = 0
                        for _ in range(radix):
                            if accumulated < gap:
                                accumulated += remainder
                            else:
                                accumulated -= gap
                                digit += 1
                        whole = whole * radix + digit
                        remainder = accumulated
                    assert (whole, remainder) == divmod(numerator, fact)
                    assert (scale < n * (fact - remainder)) == (
                        n * remainder + scale < n * fact
                    )
                    quotient = numerator
                    for divisor in range(2, n + 1):
                        quotient //= divisor
                    product = quotient
                    for divisor in range(2, n + 1):
                        product *= divisor
                    remainder = numerator - product
                    assert (quotient, remainder) == divmod(numerator, fact)
                    if n * remainder + scale < n * fact:
                        charged: list[int] = []
                        expected = certified_scaled_floor(
                            EOffset(offset), width, 4096, charged.append, radix=radix
                        )
                        assert quotient + offset * scale == expected
                        assert cost == sum(charged)
                        break
                    n += 1
                    fact *= n
                    partial = partial * n + 1
    assert overflowed
