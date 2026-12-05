"""Exact source-bound reuse of Mersenne exponent primality admission."""

from dataclasses import asdict, replace

import pytest

from number_compiler.sequences.power_numbers import numbers
from number_compiler.sequences.power_numbers.admission import (
    PrimeExponentAdmission,
    admit_prime_exponent,
)
from number_compiler.sequences.power_numbers.certificate import (
    mersenne_depth_certificate,
    mersenne_depth_for_prime_exponent,
)
from number_compiler.sequences.power_numbers.terminal_threshold import (
    terminal_threshold_probe,
)
from number_compiler.sequences.power_numbers.theorem_query import (
    resolve_special_theorem,
)
from number_compiler.sequences.power_numbers.transverse_pullback import (
    SpecialTransverseWindow,
    build_compact_transverse_pullback,
)
from number_compiler.sequences.prime.set import is_prime_u64


def test_theorem_checks_each_exponent_once_and_keeps_symbolic_factor(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = is_prime_u64
    calls: list[int] = []

    def counted(value: int) -> bool:
        calls.append(value)
        return original(value)

    monkeypatch.setattr(numbers, "is_prime_u64", counted)
    p5 = resolve_special_theorem("mersenne", 5)
    assert calls == [5]
    assert p5.primality is not None and p5.primality.status == "prime"
    calls.clear()
    p13 = resolve_special_theorem("mersenne", 13)
    assert calls == [13]
    assert p13.primality is not None
    assert "_prime_admission" not in asdict(p13)
    if p13.primality.decided:
        assert p13.primality.status == "prime"  # 8191 is prime.
    calls.clear()
    p13_factor = resolve_special_theorem(
        "mersenne", 13, collect_etale_factor=True, max_factor_products=0
    )
    assert calls == [13]
    assert p13_factor.factor_query_status == (
        "not-applicable"
        if p13_factor.source_guard.failure_bit is False
        else "product-budget-exceeded"
    )
    calls.clear()
    p9 = resolve_special_theorem("mersenne", 9)
    assert calls == [9]
    factor = p9.composite_exponent_factor
    assert factor is not None
    assert factor == numbers.MersenneNumberSpec(3)
    assert factor.materialize() == 7
    calls.clear()
    assert mersenne_depth_certificate(5).status == "prime"
    assert calls == [5]


def test_prime_admission_rejects_foreign_and_mutated_sources() -> None:
    admission = admit_prime_exponent(5)
    assert admission is not None
    assert mersenne_depth_for_prime_exponent(admission, 5, 5).status == "prime"
    with pytest.raises(ValueError, match="max_candidate_bits"):
        mersenne_depth_for_prime_exponent(admission, 5, 4)
    for other in (PrimeExponentAdmission(5), replace(admission), True, None):
        with pytest.raises(ValueError, match="foreign or stale"):
            mersenne_depth_for_prime_exponent(other, 5, 5)  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="foreign or stale"):
        mersenne_depth_for_prime_exponent(admission, 13, 13)
    with pytest.raises(ValueError, match="foreign or stale"):
        terminal_threshold_probe("mersenne", 13, _prime_admission=admission)
    with pytest.raises(ValueError, match="foreign or stale"):
        build_compact_transverse_pullback("mersenne", 13, _prime_admission=admission)
    with pytest.raises(ValueError, match="foreign or stale"):
        SpecialTransverseWindow("mersenne", 13, 26, admission)
    object.__setattr__(admission, "exponent", 13)
    with pytest.raises(ValueError, match="foreign or stale"):
        mersenne_depth_for_prime_exponent(admission, 13, 13)


def test_public_window_still_independently_checks_exponent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = is_prime_u64
    calls: list[int] = []

    def counted(value: int) -> bool:
        calls.append(value)
        return original(value)

    monkeypatch.setattr(numbers, "is_prime_u64", counted)
    assert SpecialTransverseWindow("mersenne", 13, 26).parameter == 13
    assert calls == [13]
    calls.clear()
    assert build_compact_transverse_pullback("mersenne", 13).window.parameter == 13
    assert calls == [13]
    calls.clear()
    with pytest.raises(ValueError, match="prime"):
        build_compact_transverse_pullback("mersenne", 9)
    assert calls == [9]
