"""Bounded source/cap controls for the experimental finite H producer."""

from collections.abc import Callable, Iterator
from types import SimpleNamespace

import pytest

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse import core, finite_h_runtime


@pytest.fixture(autouse=True)
def _clear_native_cache() -> Iterator[None]:
    finite_h_runtime.native_module.cache_clear()
    yield
    finite_h_runtime.native_module.cache_clear()


def _install(monkeypatch: pytest.MonkeyPatch, batch: object) -> None:
    def load() -> SimpleNamespace:
        return SimpleNamespace(finite_even_h_batch=batch)

    finite_h_runtime.native_module.cache_clear()
    monkeypatch.setattr(finite_h_runtime, "reflected_multiply_module", load)
    monkeypatch.setattr(core, "_FINITE_H_MIN_STEPS", 3)


def _pair(previous: int, current: int, base: int, multiplier: int) -> int:
    def digit(x: int, carry: int) -> int:
        return (multiplier * x + carry) % base

    def carry(x: int) -> int:
        return multiplier * x // base

    lp, hp = previous % base, previous // base
    lo, hi = current % base, current // base
    a, b, c = digit(hp, carry(lp)), digit(lo, carry(hp)), digit(hi, carry(lo))
    return digit(a, carry(b)) + base * digit(b, carry(c))


def _mock_native(
    cells: bytes, base: int, multiplier: int, pairs: int
) -> tuple[bytes, int]:
    current = cells
    for index in range(pairs):
        raw = tuple(
            _pair(previous, current_cell, base, multiplier)
            for previous, current_cell in zip((0, *current), (*current, 0), strict=True)
        )
        value = 0
        for cell in reversed(raw):
            value = value * base * base + cell
        while value and value % base == 0:
            value //= base
        if value == 0:
            raise ValueError("zero source chart")
        result = bytearray()
        while value:
            value, cell = divmod(value, base * base)
            result.append(cell)
        if len(result) > 32:
            return current, index
        current = bytes(result)
    return current, pairs


def test_multi_pair_route_and_exact_budget_differential(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def batch(
        cells: bytes, base: int, multiplier: int, pairs: int
    ) -> tuple[bytes, int]:
        calls.append(pairs)
        return _mock_native(cells, base, multiplier, pairs)

    _install(monkeypatch, batch)
    for base, multiplier in ((6, 2), (6, 3), (14, 2)):
        for seed in range(1, 101):
            for index in (0, 1, 2, 3, 4, 7, 12, 23):
                for bits in (4, 8, 16, 512):
                    monkeypatch.delenv(
                        "NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", raising=False
                    )
                    try:
                        expected = core.nth(
                            seed, index, base, multiplier, max_steps=23, max_bits=bits
                        )
                    except BudgetExhausted:
                        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
                        with pytest.raises(BudgetExhausted):
                            core.nth(
                                seed,
                                index,
                                base,
                                multiplier,
                                max_steps=23,
                                max_bits=bits,
                            )
                    else:
                        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
                        assert (
                            core.nth(
                                seed,
                                index,
                                base,
                                multiplier,
                                max_steps=23,
                                max_bits=bits,
                            )
                            == expected
                        )
    assert any(count >= 2 for count in calls)


@pytest.mark.parametrize(
    "seed,base,multiplier,states,refuse_bits,pass_bits",
    [
        (21, 6, 2, (42, 14, 28), 5, 6),
        (4, 6, 3, (12, 6, 3), 3, 4),
        (7, 14, 2, (14, 2, 4), 3, 4),
    ],
)
def test_intermediate_cap_refusal_is_exact(
    monkeypatch: pytest.MonkeyPatch,
    seed: int,
    base: int,
    multiplier: int,
    states: tuple[int, int, int],
    refuse_bits: int,
    pass_bits: int,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    _install(monkeypatch, _mock_native)
    with pytest.raises(BudgetExhausted):
        core.nth(seed, 3, base, multiplier, max_steps=3, max_bits=refuse_bits)
    assert (
        tuple(
            core.nth(seed, n, base, multiplier, max_steps=3, max_bits=pass_bits)
            for n in (1, 2, 3)
        )
        == states
    )


@pytest.mark.parametrize("base,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_reversed_trimmed_pair_capacity_and_zero(
    monkeypatch: pytest.MonkeyPatch, base: int, multiplier: int
) -> None:
    inputs = ((base**64 + 2 * base**2, 32), (base**63 + 2, 32), (base**64 + 2, 33))
    lengths: list[int] = []

    def batch(cells: bytes, radix: int, mul: int, pairs: int) -> tuple[bytes, int]:
        lengths.append(len(cells))
        return _mock_native(cells, radix, mul, pairs)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    _install(monkeypatch, batch)
    for seed, expected in inputs:
        monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", raising=False)
        literal = core.nth(seed, 3, base, multiplier, max_steps=3, max_bits=4096)
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
        assert (
            core.nth(seed, 3, base, multiplier, max_steps=3, max_bits=4096) == literal
        )
        if expected <= 32:
            assert lengths[-1] == expected
        else:
            assert len(lengths) == 2
    assert core.nth(0, 3, base, multiplier, max_steps=3, max_bits=4096) == 0
    assert len(lengths) == 2


def test_native_capacity_decline_continues_from_committed_prefix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []
    original = core.bounded_step

    def step(
        value: int,
        base: int,
        multiplier: int,
        bits: int,
        *,
        _observe_digit: Callable[[int], None] | None = None,
    ) -> int:
        calls.append(value)
        return original(value, base, multiplier, bits, _observe_digit=_observe_digit)

    expected = 21
    for _ in range(7):
        expected = original(expected, 6, 2, 512)
    monkeypatch.setattr(core, "bounded_step", step)

    def decline(cells: bytes, *_args: object) -> tuple[bytes, int]:
        return cells, 0

    _install(monkeypatch, decline)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    assert core.nth(21, 7, 6, 2, max_steps=7, max_bits=512) == expected
    assert len(calls) == 7


@pytest.mark.parametrize(
    "result",
    [
        (b"", 1),
        (bytes(33), 1),
        (b"\x24", 1),
        (b"\x00", 1),
        (b"\x01", -1),
        (b"\x01", True),
    ],
)
def test_invalid_native_continuations_are_rejected(
    monkeypatch: pytest.MonkeyPatch, result: tuple[bytes, object]
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")

    def malformed(*_args: object) -> tuple[bytes, object]:
        return result

    _install(monkeypatch, malformed)
    with pytest.raises(ArithmeticError, match="invalid finite H continuation"):
        core.nth(21, 7, 6, 2, max_steps=7, max_bits=512)


def test_short_experimental_route_never_resolves_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", raising=False)
    expected = core.nth(21, 30, 6, 2, max_steps=30, max_bits=512)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")

    def fail() -> None:
        pytest.fail("short request resolved native capability")

    monkeypatch.setattr(finite_h_runtime, "native_module", fail)
    assert core.nth(21, 30, 6, 2, max_steps=30, max_bits=512) == expected


def test_missing_native_capability_is_cached(monkeypatch: pytest.MonkeyPatch) -> None:
    calls = 0

    def absent() -> None:
        nonlocal calls
        calls += 1
        return None

    finite_h_runtime.native_module.cache_clear()
    monkeypatch.setattr(finite_h_runtime, "reflected_multiply_module", absent)
    try:
        assert finite_h_runtime.try_finite_prefix(21, 6, 2, 31, 512) is None
        assert finite_h_runtime.try_finite_prefix(21, 6, 2, 31, 512) is None
        assert calls == 1
    finally:
        finite_h_runtime.native_module.cache_clear()
