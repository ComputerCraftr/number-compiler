"""The GF(2) predecessor source agrees with literal polynomial division."""

from __future__ import annotations

import pytest

from number_compiler.sequences.power_numbers.predecessor_source import (
    PredecessorSource,
    predecessor_source,
)


def _gf2_product(left: int, right: int) -> int:
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


@pytest.mark.parametrize(("degree", "shift"), [(3, 2), (3, 1), (5, 1), (5, 4)])
@pytest.mark.parametrize("k", range(8))
def test_predecessor_is_literal_gf2_polynomial(degree: int, shift: int, k: int) -> None:
    source = predecessor_source(degree, shift, k=k)
    n = 1 << k
    polynomial = (1 << degree) | (1 << shift) | 1
    result = 0
    for j in range(source.length):
        bit = source.period[j % source.period_length]
        if j >= shift * n:
            bit ^= source.period[(j - shift * n) % source.period_length]
        if j >= degree * n:
            bit ^= source.period[(j - degree * n) % source.period_length]
        result |= bit << j
    assert _gf2_product(polynomial, result) == (
        1 | (1 << (shift * n)) | (1 << (degree * n))
    )
    numerator = sum(c * (1 << (n * j)) for j, c in enumerate(source.numerator))
    assert numerator == result * source.denominator
    assert result.bit_length() == source.length
    source.validate()


def test_source_refuses_foreign_and_mutated_metadata() -> None:
    with pytest.raises(TypeError, match="checked issuer"):
        PredecessorSource()
    with pytest.raises(ValueError, match="grammar"):
        predecessor_source(5, 2, k=1)
    with pytest.raises(ValueError, match="bound"):
        predecessor_source(3, 1, k=4097)
    source = predecessor_source(5, 4, k=6)
    object.__setattr__(source, "phase", 1)
    with pytest.raises(ValueError, match="changed"):
        source.validate()
