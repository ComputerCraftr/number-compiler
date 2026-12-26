"""Query-local source reuse preserves independent witnesses and work limits."""

import builtins
from collections.abc import Callable
from contextlib import AbstractContextManager, nullcontext
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    certified_scaled_floor,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    exact_root,
    integer_root,
)
from number_compiler.sequences.xor_rev8 import fixed_marker_band, fixed_marker_check
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    FixedMarkerSourceCache,
)
from tests.support.octal_word_fixture import install_octal_word_spy


def source_mode(cached: bool) -> AbstractContextManager[object]:
    """Disable reuse at the optional band boundary for the reference run."""
    if cached:
        return nullcontext()

    def uncached(
        source: Fraction | RootSeed | PiOffset,
        multiplier: int,
        start: int,
        count: int,
        *,
        max_state_bits: int,
        max_work: int,
        max_tail_digits: int,
        certify_high: bool,
        allow_native: bool,
        _source_cache: FixedMarkerSourceCache,
    ) -> fixed_marker_band.FixedMarkerBand:
        return fixed_marker_band.fixed_marker_band(
            source,
            multiplier,
            start,
            count,
            max_state_bits=max_state_bits,
            max_work=max_work,
            max_tail_digits=max_tail_digits,
            certify_high=certify_high,
            allow_native=allow_native,
        )

    return patch("number_compiler.api.xor_real.fixed_marker_band", uncached)


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_query_reuses_acquisition_without_changing_witnesses(
    source: Fraction | RootSeed | PiOffset, multiplier: int
) -> None:
    def run(cached: bool) -> tuple[object, tuple[object, ...], tuple[int, ...]]:
        with (
            source_mode(cached),
            patch.object(
                fixed_marker_band, "divmod", side_effect=builtins.divmod, create=True
            ) as issued,
            patch.object(
                fixed_marker_check, "divmod", side_effect=builtins.divmod, create=True
            ) as checked,
            patch.object(fixed_marker_band, "integer_root", wraps=integer_root) as root,
            patch.object(
                fixed_marker_band,
                "certified_scaled_floor",
                wraps=certified_scaled_floor,
            ) as pi,
            patch.object(
                fixed_marker_band,
                "check_fixed_marker_witness",
                wraps=fixed_marker_check.check_fixed_marker_witness,
            ) as witness,
        ):
            value = NumberCompiler(shared_cache=False).xor_real(source, multiplier)
            result = value.high_support(high_scan=12, fractional_digits=12)
            witnesses = tuple(call.args[4] for call in witness.call_args_list)
            counts = (
                issued.call_count,
                checked.call_count,
                root.call_count,
                pi.call_count,
            )
        return result, witnesses, counts

    baseline, baseline_witnesses, before = run(False)
    result, witnesses, after = run(True)
    assert result == baseline
    if len(baseline_witnesses) == 4:
        assert witnesses == (
            baseline_witnesses[0],
            baseline_witnesses[1],
            baseline_witnesses[3],
        )
    else:
        assert witnesses == baseline_witnesses
    assert len(witnesses) == 3 and after[1] <= before[1]
    assert after[0] < before[0]
    if type(source) is RootSeed:
        assert after[2] < before[2]
    if type(source) is PiOffset:
        assert after[3] < before[3]


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_query_cache_preserves_first_work_refusal(
    source: Fraction | RootSeed | PiOffset, multiplier: int
) -> None:
    def run(work: int, cached: bool) -> tuple[str, object]:
        with source_mode(cached):
            try:
                return "value", NumberCompiler(shared_cache=False).xor_real(
                    source, multiplier, max_work=work
                ).high_support(high_scan=12, fractional_digits=12)
            except BudgetExhausted as error:
                return "budget", str(error)

    low, high = 0, 1_000_000
    while high - low > 1:
        middle = (low + high) // 2
        if run(middle, False)[0] == "value":
            high = middle
        else:
            low = middle
    assert run(high - 1, True) == run(high - 1, False)
    assert run(high, True) == run(high, False)
    for work in (1, 100, 1000, 10_000, 100_000):
        assert run(work, True) == run(work, False)


@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_cache_binding_and_changed_digits_fail_closed(
    source: Fraction | RootSeed | PiOffset,
) -> None:
    cache = FixedMarkerSourceCache(source, 8192)

    def read(value: Fraction | RootSeed | PiOffset, bits: int = 8192) -> None:
        fixed_marker_band.fixed_marker_band(
            value,
            2,
            8,
            4,
            max_state_bits=bits,
            max_work=1_000_000,
            max_tail_digits=64,
            _source_cache=cache,
        )

    read(source)
    with pytest.raises(ValueError, match="cache binding"):
        read(Fraction(9, 7))
    with pytest.raises(ValueError, match="cache binding"):
        read(source, 4096)
    assert cache.fractional_digits
    cache.fractional_digits[0] = (cache.fractional_digits[0] + 1) % 8
    with pytest.raises(ValueError, match="source prefix|root bracket|pi prefix"):
        read(source)


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_cache_matches_uncached_across_observation_shapes(
    source: Fraction | RootSeed | PiOffset, multiplier: int
) -> None:
    def run(scan: int, fraction: int, cached: bool) -> tuple[str, object]:
        with source_mode(cached):
            try:
                result = NumberCompiler(shared_cache=False).xor_real(source, multiplier)
                return "value", result.high_support(
                    high_scan=scan, fractional_digits=fraction
                )
            except BudgetExhausted as error:
                return "budget", str(error)

    for scan, fraction in ((1, 1), (3, 7), (12, 12), (32, 24)):
        assert run(scan, fraction, True) == run(scan, fraction, False)


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_cache_preserves_state_and_tail_refusals(
    source: Fraction | RootSeed | PiOffset, multiplier: int
) -> None:
    def run(bits: int, tail: int, cached: bool) -> tuple[str, object]:
        with source_mode(cached):
            try:
                value = NumberCompiler(shared_cache=False).xor_real(
                    source, multiplier, max_state_bits=bits, max_tail_digits=tail
                )
                return "value", value.high_support(high_scan=12, fractional_digits=12)
            except (BudgetExhausted, ValueError) as error:
                return type(error).__name__, str(error)

    for bits in (1, 8, 32, 64, 128, 256, 4096):
        assert run(bits, 64, True) == run(bits, 64, False)
    for tail in (1, 2, 4, 64):
        assert run(4096, tail, True) == run(4096, tail, False)


def test_source_cache_lifetime_is_one_high_support_query() -> None:
    value = NumberCompiler(shared_cache=False).xor_real(PiOffset(120), 2)
    with patch.object(
        fixed_marker_band, "certified_scaled_floor", wraps=certified_scaled_floor
    ) as pi:
        first = value.high_support(high_scan=12, fractional_digits=12)
        first_calls = pi.call_count
        second = value.high_support(high_scan=12, fractional_digits=12)
    assert first == second and first_calls > 0 and pi.call_count == 2 * first_calls


def test_pi_enclosure_only_caches_success_and_replays_total_charge() -> None:
    source = PiOffset(120)
    cache = FixedMarkerSourceCache(source, 4096)
    calls = 0

    def floor(
        _source: CertifiedReal, _digits: int, _bits: int, charge: Callable[[int], None]
    ) -> int:
        nonlocal calls
        calls += 1
        for amount in (1, 2, 3):
            charge(amount)
        return 42

    def limited(budget: int) -> Callable[[int], None]:
        def charge(amount: int) -> None:
            nonlocal budget
            if amount > budget:
                raise BudgetExhausted("fixed-marker source exceeds work budget")
            budget -= amount

        return charge

    with pytest.raises(BudgetExhausted):
        cache.certified_floor(source, 8, limited(5), floor)
    assert cache.certified_floors == {}
    assert cache.certified_floor(source, 8, limited(6), floor) == 42
    assert cache.certified_floors == {8: (42, 6)} and calls == 2
    with pytest.raises(BudgetExhausted):
        cache.certified_floor(source, 8, limited(5), floor)
    assert cache.certified_floor(source, 8, limited(6), floor) == 42 and calls == 2


@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_cache_never_extends_past_a_checked_read(
    source: Fraction | RootSeed | PiOffset,
) -> None:
    cache = FixedMarkerSourceCache(source, 4096)
    with (
        patch(
            "number_compiler.api.xor_real.FixedMarkerSourceCache", return_value=cache
        ),
        patch.object(
            fixed_marker_band,
            "check_fixed_marker_witness",
            wraps=fixed_marker_check.check_fixed_marker_witness,
        ) as witness,
    ):
        NumberCompiler(shared_cache=False).xor_real(source, 2).high_support(
            high_scan=12, fractional_digits=12
        )
    lengths = tuple(len(call.args[4].fraction_msd) for call in witness.call_args_list)
    assert len(lengths) == 3
    assert len(cache.fractional_digits) == max(lengths)


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_query_cache_keeps_single_native_crossing(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction | RootSeed | PiOffset,
    multiplier: int,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    expected = (
        NumberCompiler(shared_cache=False)
        .xor_real(source, multiplier)
        .high_support(high_scan=12, fractional_digits=12)
    )
    calls = install_octal_word_spy(monkeypatch)
    result = (
        NumberCompiler(shared_cache=False)
        .xor_real(source, multiplier)
        .high_support(high_scan=12, fractional_digits=12)
    )
    assert result == expected and len(calls) == 1


def test_root_anchor_and_classification_are_published_only_after_check() -> None:
    source = RootSeed(2, Fraction(2))
    cache = FixedMarkerSourceCache(source, 8192)

    def read(start: int, count: int) -> fixed_marker_band.FixedMarkerBand:
        return fixed_marker_band.fixed_marker_band(
            source,
            2,
            start,
            count,
            max_state_bits=8192,
            max_work=1_000_000,
            max_tail_digits=64,
            allow_native=False,
            _source_cache=cache,
        )

    with (
        patch.object(fixed_marker_band, "exact_root", wraps=exact_root) as exact,
        patch.object(fixed_marker_band, "integer_root", wraps=integer_root) as root,
    ):
        first = read(0, 1)
        assert cache.root_whole == 1
        second = read(first.integer_width, 12)
        assert exact.call_count == 1
        assert sum(call.args == (2, 2) for call in root.call_args_list) == 1
    baseline = fixed_marker_band.fixed_marker_band(
        source,
        2,
        first.integer_width,
        12,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        allow_native=False,
    )
    assert second == baseline
    cache.root_whole = 0
    cache.whole_digits = None
    with pytest.raises(ValueError):
        read(0, 1)


def test_root_classification_does_not_publish_after_failed_witness() -> None:
    source = RootSeed(2, Fraction(2))
    cache = FixedMarkerSourceCache(source, 8192)
    with patch.object(
        fixed_marker_band,
        "check_fixed_marker_witness",
        side_effect=ValueError("forged"),
    ):
        with pytest.raises(ValueError, match="forged"):
            fixed_marker_band.fixed_marker_band(
                source,
                2,
                0,
                1,
                max_state_bits=8192,
                max_work=1_000_000,
                max_tail_digits=64,
                _source_cache=cache,
            )
    assert cache.root_whole is None


def test_zero_root_anchor_is_reusable_without_normalizing_perfect_roots() -> None:
    source = RootSeed(2, Fraction(1, 2))
    cache = FixedMarkerSourceCache(source, 8192)
    with patch.object(fixed_marker_band, "exact_root", wraps=exact_root) as exact:
        for _ in range(2):
            fixed_marker_band.fixed_marker_band(
                source,
                2,
                0,
                1,
                max_state_bits=8192,
                max_work=1_000_000,
                max_tail_digits=64,
                allow_native=False,
                _source_cache=cache,
            )
        assert cache.root_whole == 0 and exact.call_count == 1
    perfect = RootSeed(3, Fraction(1, 8))
    perfect_cache = FixedMarkerSourceCache(perfect, 8192)
    fixed_marker_band.fixed_marker_band(
        perfect,
        2,
        0,
        1,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        allow_native=False,
        _source_cache=perfect_cache,
    )
    assert perfect_cache.root_whole is None
