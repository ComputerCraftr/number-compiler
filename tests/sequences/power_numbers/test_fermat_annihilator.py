"""Source-bound Fermat annihilator admission and its theorem consumer."""

from dataclasses import replace
from math import gcd, isqrt

import pytest

from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_FIVE_BINOMIAL_FACTOR,
    FERMAT_SIX_ANNIHILATOR_METHOD,
    fermat_depth_certificate,
)
from number_compiler.sequences.power_numbers.fermat_order_witness import (
    F6_BASE_THREE_ANNIHILATOR,
    verifies_fermat_composite,
)
from number_compiler.sequences.power_numbers.theorem_query import (
    resolve_special_theorem,
)


@pytest.mark.parametrize(
    ("index", "base", "order", "prime_divisors"),
    [
        (5, 3, 11_167_360, (2, 5, 17_449)),
        (5, 5, 6_700_416, (2, 3, 17_449)),
        (6, 3, 10_293_904_460_540_160, (2, 3, 5, 17, 47, 373, 2_998_279)),
        (6, 5, 14_411_466_244_756_224, (2, 3, 7, 17, 47, 373, 2_998_279)),
    ],
)
def test_supplied_orders_are_minimal_by_independent_prime_divisor_checks(
    index: int, base: int, order: int, prime_divisors: tuple[int, ...]
) -> None:
    modulus = (1 << (1 << index)) + 1
    assert pow(base, order, modulus) == 1
    remaining = order
    for divisor in prime_divisors:
        assert all(divisor % trial for trial in range(2, isqrt(divisor) + 1))
        assert remaining % divisor == 0
        assert pow(base, order // divisor, modulus) != 1
        while remaining % divisor == 0:
            remaining //= divisor
    assert remaining == 1


def test_preissued_annihilator_is_checked_without_asserting_minimal_order() -> None:
    evidence = F6_BASE_THREE_ANNIHILATOR
    modulus = (1 << 64) + 1
    assert gcd(evidence.exponent, modulus - 1) == 256
    assert pow(evidence.base, evidence.exponent, modulus) == 1
    assert pow(evidence.base, 256, modulus) != 1
    assert verifies_fermat_composite(evidence)
    for changed in (
        replace(evidence, index=5),
        replace(evidence, base=5),
        replace(evidence, exponent=evidence.exponent - 1),
        replace(evidence, exponent=0),
        replace(evidence, exponent=1 << 64),
    ):
        assert not verifies_fermat_composite(changed)
    for field, value in (("index", 6.0), ("base", 3.0), ("exponent", True)):
        changed = replace(evidence)
        object.__setattr__(changed, field, value)
        assert not verifies_fermat_composite(changed)


def test_live_theorem_consumer_uses_only_admitted_source() -> None:
    result = resolve_special_theorem("fermat", 6)
    assert result.primality is not None
    assert result.primality.status == "composite"
    assert result.primality.method == FERMAT_SIX_ANNIHILATOR_METHOD
    assert result.primality.specialization_raw_squarings == (
        F6_BASE_THREE_ANNIHILATOR.exponent.bit_length() - 1 + 8
    )
    assert result.factor_witness is None
    assert fermat_depth_certificate(5).factor_witness == FERMAT_FIVE_BINOMIAL_FACTOR
    assert (
        resolve_special_theorem("fermat", 6, use_terminal_certificate=False).primality
        is None
    )
