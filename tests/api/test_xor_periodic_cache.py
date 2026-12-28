"""Reuse checked periodic source digits across one XOR continuation only."""

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.api.xor_real import XorRealValue
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.rational import scale_product
from number_compiler.sequences.xor_rev8 import fixed_marker_band as band_owner
from number_compiler.sequences.xor_rev8 import periodic_source
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    check_fixed_marker_witness,
)
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    FixedMarkerSourceCache,
)


def _baseline(value: XorRealValue) -> Fraction:
    assert type(value.source) is Fraction
    allocation = value.max_work // 2
    if allocation < 1:
        raise BudgetExhausted("periodic XOR continuation exceeds work budget")
    fraction = periodic_source.periodic_fraction(
        value.source,
        value.multiplier,
        max_state_bits=value.max_state_bits,
        max_work=allocation,
        max_tail_digits=value.max_tail_digits,
    )
    high = replace(value, max_work=value.max_work - allocation).high_support()
    if (
        high.integer_component.bit_length() + fraction.denominator.bit_length() + 1
        > value.max_state_bits
    ):
        raise BudgetExhausted("periodic XOR result exceeds state budget")
    return high.integer_component + fraction


def _outcome(action: Callable[[], Fraction]) -> tuple[str, str]:
    try:
        return "ok", str(action())
    except (ValueError, BudgetExhausted) as error:
        return type(error).__name__, str(error)


def test_periodic_handoff_reuses_source_but_rechecks_all_witnesses(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    value = XorRealValue(
        Fraction(1, 97),
        2,
        max_steps=2,
        max_state_bits=4096,
        max_work=1000000,
        max_tail_digits=64,
    )
    original = scale_product

    def measure(action: Callable[[], Fraction]) -> tuple[Fraction, int, int]:
        calls = 0

        def scale(left: int, right: int, bits: int, *, label: str) -> int:
            nonlocal calls
            if right == 8:
                calls += 1
            return original(left, right, bits, label=label)

        with (
            patch.object(band_owner, "scale_product", scale),
            patch.object(
                band_owner,
                "check_fixed_marker_witness",
                wraps=check_fixed_marker_witness,
            ) as check,
        ):
            result = action()
        return result, calls, check.call_count

    baseline, old_digits, old_checks = measure(lambda: _baseline(value))
    actual, new_digits, new_checks = measure(value.next_rational)
    assert actual == baseline == Fraction(473, 3195660)
    assert (old_digits, new_digits) == (30, 12)
    assert old_checks == new_checks == 4


def test_periodic_witness_reuses_issued_prefix_and_keeps_refusal_private() -> None:
    source = Fraction(1, 97)
    cache = FixedMarkerSourceCache(source, 4096)
    original = scale_product
    source_steps = 0

    def scale(left: int, right: int, bits: int, *, label: str) -> int:
        nonlocal source_steps
        source_steps += int(right == 8)
        return original(left, right, bits, label=label)

    with (
        patch.object(band_owner, "scale_product", scale),
        patch.object(
            band_owner, "check_fixed_marker_witness", wraps=check_fixed_marker_witness
        ) as check,
    ):
        assert periodic_source.periodic_fraction(
            source, 2, max_state_bits=4096, max_work=500_000, max_tail_digits=64
        ) == Fraction(473, 3195660)
    assert source_steps == 2
    assert check.call_count == 1

    with patch.object(
        band_owner, "check_fixed_marker_witness", side_effect=ValueError("bad witness")
    ):
        with pytest.raises(ValueError, match="bad witness"):
            periodic_source.periodic_fraction(
                source,
                2,
                max_state_bits=4096,
                max_work=500_000,
                max_tail_digits=64,
                _source_cache=cache,
            )
    assert not cache.fractional_digits
    assert cache.rational_remainder is None
    assert cache.whole_digits is None
    assert cache.last_checked is None


@pytest.mark.parametrize(
    "source,multiplier", ((Fraction(1, 53), 2), (Fraction(1, 11), 3))
)
def test_periodic_witness_preserves_each_checker_charge(
    source: Fraction, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    value = XorRealValue(source, multiplier, max_work=1_000_000, max_state_bits=4096)
    witness = cast(Callable[..., int | None], check_fixed_marker_witness)
    band = cast(Callable[..., object], band_owner.fixed_marker_band)

    def measure(reuse: bool) -> tuple[Fraction, list[int]]:
        charges: list[int] = []

        def check(*args: object, **kwargs: object) -> int | None:
            charge = cast(Callable[[int], None], kwargs["charge"])
            total = 0

            def counted(units: int) -> None:
                nonlocal total
                total += units
                charge(units)

            kwargs["charge"] = counted
            try:
                return witness(*args, **kwargs)
            finally:
                charges.append(total)

        def original_acquisition(*args: object, **kwargs: object) -> object:
            kwargs["_source_cache"] = None
            return band(*args, **kwargs)

        with patch.object(band_owner, "check_fixed_marker_witness", check):
            if reuse:
                result = value.next_rational()
            else:
                with patch.object(
                    periodic_source, "fixed_marker_band", original_acquisition
                ):
                    result = value.next_rational()
        return result, charges

    actual = measure(True)
    baseline = measure(False)
    assert actual == baseline
    assert len(actual[1]) == 4


@pytest.mark.parametrize("source", (Fraction(1, 7), Fraction(1, 2), Fraction(1, 97)))
@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("budget", (1, 1000, 10000, 30000, 60000, 1000000))
def test_periodic_handoff_preserves_exact_results_and_refusals(
    source: Fraction,
    multiplier: int,
    budget: int,
) -> None:
    value = XorRealValue(
        source,
        multiplier,
        max_steps=2,
        max_state_bits=4096,
        max_work=budget,
        max_tail_digits=64,
    )
    assert _outcome(value.next_rational) == _outcome(lambda: _baseline(value))


@pytest.mark.parametrize("tamper_kind", ("digit", "remainder"))
def test_periodic_handoff_rejects_tampered_or_foreign_cache(
    monkeypatch: pytest.MonkeyPatch,
    tamper_kind: str,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    value = XorRealValue(
        Fraction(1, 97),
        2,
        max_steps=2,
        max_state_bits=4096,
        max_work=1000000,
        max_tail_digits=64,
    )
    foreign = FixedMarkerSourceCache(Fraction(1, 7), 4096)
    with pytest.raises(ValueError, match="cache binding changed"):
        value.high_support(_source_cache=foreign)
    original = periodic_source.periodic_fraction

    def tamper(
        source: Fraction,
        multiplier: int,
        *,
        max_state_bits: int,
        max_work: int,
        max_tail_digits: int,
        _source_cache: FixedMarkerSourceCache | None = None,
    ) -> Fraction:
        result = original(
            source,
            multiplier,
            max_state_bits=max_state_bits,
            max_work=max_work,
            max_tail_digits=max_tail_digits,
            _source_cache=_source_cache,
        )
        assert _source_cache is not None and _source_cache.fractional_digits
        if tamper_kind == "digit":
            _source_cache.fractional_digits[0] ^= 1
        else:
            assert _source_cache.rational_remainder is not None
            _source_cache.rational_remainder ^= 1
        return result

    with patch.object(periodic_source, "periodic_fraction", tamper):
        with pytest.raises(ValueError):
            value.next_rational()


@pytest.mark.parametrize(
    ("source", "minimum", "expected"),
    (
        (Fraction(1, 7), 7411, Fraction(5, 7)),
        (Fraction(1, 2), 7003, Fraction(17, 32)),
        (Fraction(1, 97), 44344, Fraction(473, 3195660)),
    ),
)
def test_periodic_handoff_preserves_tight_work_boundary(
    source: Fraction, minimum: int, expected: Fraction
) -> None:
    kwargs = dict(max_steps=2, max_state_bits=4096, max_tail_digits=64)
    assert (
        XorRealValue(source, 2, max_work=minimum, **kwargs).next_rational() == expected
    )
    below = XorRealValue(source, 2, max_work=minimum - 1, **kwargs)
    assert _outcome(below.next_rational) == _outcome(lambda: _baseline(below))
    with pytest.raises(BudgetExhausted):
        below.next_rational()


@pytest.mark.parametrize("max_state_bits", (4, 10, 64, 4096))
@pytest.mark.parametrize("max_tail_digits", (1, 2, 3, 64))
def test_periodic_handoff_preserves_state_and_tail_refusals(
    max_state_bits: int, max_tail_digits: int
) -> None:
    value = XorRealValue(
        Fraction(1, 97),
        2,
        max_steps=2,
        max_state_bits=max_state_bits,
        max_work=1000000,
        max_tail_digits=max_tail_digits,
    )
    assert _outcome(value.next_rational) == _outcome(lambda: _baseline(value))
