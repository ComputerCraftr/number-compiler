"""Exact checkpoint-scale interval and bounded low-residue leaf controls."""

from collections.abc import Callable
from fractions import Fraction
from random import Random
from typing import cast

import pytest

from number_compiler.kernels import native_continuant_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_continued_fraction_cylinder as cf
from number_compiler.sequences.antihydra.mahler_cf_dyadic_terminal import extend_dyadic
from number_compiler.sequences.antihydra.mahler_cf_fractional_path import FractionalPath


def _method(name: str) -> Callable[..., tuple[int, int, int, int, int, int, int]]:
    method = getattr(native_continuant_module(), name, None)
    if method is None:
        pytest.skip(f"{name} unavailable")
    return cast(Callable[..., tuple[int, int, int, int, int, int, int]], method)


@pytest.mark.validation
def test_batch_exact_guards() -> None:
    f = _method("fractional_batch")
    rng = Random(88)
    scale = 1 << 488
    for j in range(3000):
        lo = rng.randrange(scale // 2 + 1)
        hi = min(scale // 2, lo + rng.randrange(1 << rng.randrange(489)))
        limit = rng.randrange(301)
        if j % 10 == 0:
            hi = lo
        for atlas in (False, True):
            n, g, i, lower, u, a, b = f(lo, hi, limit, atlas)
            ref = FractionalPath()
            ref.extend(Fraction(lo, scale), Fraction(hi, scale), n)
            assert (n, g, i, lower, u) == (
                ref.extent,
                ref.gain,
                ref.innovation,
                ref.lower,
                ref.upper,
            )
            assert (
                a * (1 << n) <= g * lo - i * scale <= g * hi - i * scale <= b * (1 << n)
            )
            assert 0 <= a <= b <= scale // 2
    for args in (
        (-1, 0, 1),
        (True, 1, 1),
        (0, 1 << 513, 1),
        (2, 1, 4),
        (0, scale // 2 + 1, 1),
        (0, 1, 301),
    ):
        with pytest.raises((ValueError, OverflowError, TypeError)):
            f(*args)


@pytest.mark.validation
def test_batch_half_grid_and_branch_boundaries() -> None:
    f = _method("fractional_batch")
    scale = 1 << 488
    # These are physical branch thresholds, with adjacent half-grid points.
    points = {0, scale // 2}
    for center in (scale // 3, (2 * scale) // 9):
        points.update((center - 1, center, center + 1))
    for lo in sorted(points):
        for hi in (lo, min(scale // 2, lo + 1)):
            for limit in (1, 2, 11, 12, 13, 299, 300):
                for atlas in (False, True):
                    n, g, i, lower, upper, a, b = f(lo, hi, limit, atlas)
                    ref = FractionalPath()
                    ref.extend(Fraction(lo, scale), Fraction(hi, scale), n)
                    assert (n, g, i, lower, upper) == (
                        ref.extent,
                        ref.gain,
                        ref.innovation,
                        ref.lower,
                        ref.upper,
                    )
                    assert 0 <= a <= b <= scale // 2
                    assert a * (1 << n) <= g * lo - i * scale
                    assert g * hi - i * scale <= b * (1 << n)


@pytest.mark.validation
def test_batch_rational_recenter() -> None:
    f = _method("fractional_batch")
    rng = Random(17)
    for j in range(500):
        d = (1 << rng.randrange(5, 500)) + rng.randrange(500)
        a = rng.randrange(d // 2 + 1)
        lo, hi = Fraction(a, d), Fraction(min(d // 2, a + rng.randrange(10)), d)
        if j % 50 == 0:
            lo, hi = Fraction(1, 3) - Fraction(1, 3 * d), Fraction(1, 3)
        elif j % 50 == 1:
            lo, hi = Fraction(1, 3), Fraction(1, 3) + Fraction(1, 3 * d)
        ref = FractionalPath()
        ref.extend(lo, hi, 512)
        got = FractionalPath()
        extend_dyadic(got, lo, hi, 512, f, scale_bits=488, max_terminal=300)
        assert got == ref


@pytest.mark.validation
def test_batch_actual_consumer(monkeypatch: pytest.MonkeyPatch) -> None:
    _method("fractional_batch")
    for k in ("DYADIC", "RECIPROCAL", "CONTINUANT", "PREPARED_PREFIX"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_" + k, "1")
    for strict in ("0", "1"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR", strict)
        for shared in (True, False):
            for h, cap in (
                (1024, 135),
                (1024, 136),
                (2048, 269),
                (4096, 539),
                (4096, 540),
                (4096, 20000),
            ):
                monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "0")
                ledger = ResourceLedger()
                ref = cf.continued_fraction_cylinder(
                    h, cap, ledger=ledger, shared_cache=shared
                )
                assert ledger.nodes == ledger.entries == 0
                monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "1")
                ledger = ResourceLedger()
                got = cf.continued_fraction_cylinder(
                    h, cap, ledger=ledger, shared_cache=shared
                )
                assert got == ref and ledger.nodes == ledger.entries == 0
                assert 0 < ledger.counters["mahler_cf_native_guard_calls"] < 100
                if h == 4096:
                    assert got["status"] == ("unknown" if cap == 539 else "available")
                    assert got["coefficient_count"] == min(cap, 540)


@pytest.mark.validation
def test_reciprocal_cursor_reuses_partial_guard_before_recenter(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    native = native_continuant_module()
    terminal = _method("fractional_batch")
    for key in ("DYADIC", "RECIPROCAL", "CONTINUANT", "PREFIX_CURSOR"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_" + key, "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "0")
    expected = cf.continued_fraction_cylinder(4096, 540, ledger=ResourceLedger())
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "1")
    spans: list[int] = []

    def observed(left: int, right: int, limit: int) -> tuple[int, ...]:
        result = terminal(left, right, limit)
        spans.append(result[0])
        return result

    monkeypatch.setattr(native, "fractional_batch", observed)
    ledger = ResourceLedger()
    actual = cf.continued_fraction_cylinder(4096, 540, ledger=ledger)
    assert actual == expected
    assert 0 not in spans
    assert len(spans) == ledger.counters["mahler_cf_native_guard_calls"] == 20
    assert ledger.nodes == ledger.entries == 0


def test_batch_missing_native_method(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_DYADIC", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "0")
    ref = cf.continued_fraction_cylinder(4096, 540, ledger=ResourceLedger())
    monkeypatch.setattr(cf, "native_continuant_module", lambda: None)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_BATCH", "1")
    assert cf.continued_fraction_cylinder(4096, 540, ledger=ResourceLedger()) == ref


@pytest.mark.validation
def test_batch_interruption_releases_source(monkeypatch: pytest.MonkeyPatch) -> None:
    _method("fractional_batch")
    for k in ("DYADIC", "RECIPROCAL", "CONTINUANT", "PREFIX_CURSOR", "BATCH"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_" + k, "1")
    m = native_continuant_module()
    original = _method("fractional_batch")

    def interrupted(*_args: object) -> None:
        raise KeyboardInterrupt

    monkeypatch.setattr(m, "fractional_batch", interrupted)
    ledger = ResourceLedger()
    with pytest.raises(KeyboardInterrupt):
        cf.continued_fraction_cylinder(4096, 540, ledger=ledger)
    assert ledger.nodes == ledger.entries == 0
    monkeypatch.setattr(m, "fractional_batch", original)
    assert (
        cf.continued_fraction_cylinder(4096, 540, ledger=ledger)["coefficient_count"]
        == 540
    )
    assert ledger.nodes == ledger.entries == 0
