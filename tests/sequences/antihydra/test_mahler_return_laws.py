"""Exact chart and selected coefficient controls for admitted odd returns."""

from math import comb
from random import Random

import pytest

from number_compiler.arithmetic.fields.consumer_pullback import ExactRational
from number_compiler.arithmetic.fields.gain_coefficient import (
    GainWork,
    centered_odd_return_coefficient,
)
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_return_laws import (
    odd_return_admits,
    odd_return_chart,
    odd_return_clock,
    repeated_fractional_fixed_point,
)


def _action(exponent: int) -> MahlerJointFutureAction:
    return MahlerJointFutureAction.bit(1).then(
        MahlerJointFutureAction.zero_run(exponent - 1)
    )


def test_return_chart_endpoints_and_source_guard() -> None:
    for q in range(2, 20):
        source = (pow(3, -1, 1 << (q + 1)) * ((1 << q) - 1)) % (1 << (q + 1))
        source += 1 << (q + 1)
        action = _action(q)
        chart = odd_return_chart(q)
        left, right = chart.lower, chart.upper
        assert chart.contains(left) and not chart.contains(right)
        middle = (left + right) / ExactRational(2)
        if middle < ExactRational(1, 2):
            assert odd_return_clock(middle, max_extent=q) == q
            assert odd_return_clock(left, max_extent=q) == q
            assert odd_return_clock(right, max_extent=q) != q
            assert odd_return_clock(middle, max_extent=q - 1) is None
            assert odd_return_admits(action, source, middle, next_odd=True)
            assert not odd_return_admits(
                action, source + (1 << q), middle, next_odd=True
            )
            assert not odd_return_admits(action, source, right, next_odd=True)
            endpoint = action.fraction_endpoint(middle)
            assert ExactRational(1, 3) <= endpoint < ExactRational(1, 2)


def test_endpoint_safe_cannot_bypass_intermediate_guard() -> None:
    action = MahlerJointFutureAction.bit(0).then(MahlerJointFutureAction.bit(1))
    fixed = ExactRational(2, 5)
    assert action.gain * fixed.numerator - action.innovation * fixed.denominator == (
        action.source_modulus * fixed.numerator
    )
    assert not action.guard.contains(fixed)
    assert repeated_fractional_fixed_point(action) is None


def test_odd_return_coefficient_against_literal_polynomial() -> None:
    random = Random(90)
    modulus = 256
    for _ in range(300):
        q = random.randrange(1, 40)
        order = random.randrange(0, 13)
        source = tuple(random.randrange(modulus) for _ in range(order + 1))
        scale = random.randrange(modulus)
        expected = list(source)
        current_scale = scale
        for tick in range(q):
            expected = [
                (
                    3 * value
                    + (expected[k - 1] if k else 0)
                    + (current_scale if tick == 0 and k == 0 else 0)
                )
                % modulus
                for k, value in enumerate(expected)
            ]
            current_scale = 2 * current_scale % modulus
        actual = centered_odd_return_coefficient(
            source, exponent=q, source_scale=scale, precision=8, work=GainWork(1000000)
        )
        assert actual == expected[order]
        assert comb(q, 0) == 1
    with pytest.raises(ValueError):
        centered_odd_return_coefficient(
            (1,), exponent=0, source_scale=1, precision=8, work=GainWork(1)
        )
