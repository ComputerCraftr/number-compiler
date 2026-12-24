"""Bounded executable alignment controls, not a native refinement proof."""

from collections.abc import Callable
from types import SimpleNamespace

import pytest

from number_compiler.api.cli import main
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse import core, finite_h_runtime


def _reverse(value: int, radix: int) -> int:
    result = 0
    while value:
        value, digit = divmod(value, radix)
        result = result * radix + digit
    return result


def _oracle_batch(
    cells: bytes, radix: int, multiplier: int, pairs: int
) -> tuple[bytes, int]:
    """Independent integer oracle for test use; production does not replay rows."""
    base = radix * radix
    original = cells
    chart = sum(cell * base**i for i, cell in enumerate(cells))
    for index in range(pairs):
        physical = multiplier * chart
        physical = multiplier * _reverse(physical, radix)
        physical = multiplier * _reverse(physical, radix)
        chart = physical // multiplier
        digits = bytearray()
        while chart:
            chart, digit = divmod(chart, base)
            digits.append(digit)
        if len(digits) > 32:
            return original, index
        original = bytes(digits)
        chart = sum(cell * base**i for i, cell in enumerate(original))
    return original, pairs


@pytest.mark.parametrize(
    "family,radix,multiplier", [("2rev6", 6, 2), ("3rev6", 6, 3), ("2rev14", 14, 2)]
)
@pytest.mark.parametrize("tick", [30, 31])
def test_registered_physical_route_and_chart(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    family: str,
    radix: int,
    multiplier: int,
    tick: int,
) -> None:
    calls: list[bytes] = []

    def batch(cells: bytes, b: int, m: int, pairs: int) -> tuple[bytes, int]:
        assert (b, m) == (radix, multiplier)
        calls.append(cells)
        return _oracle_batch(cells, b, m, pairs)

    monkeypatch.setattr(
        finite_h_runtime,
        "native_module",
        lambda: SimpleNamespace(finite_even_h_batch=batch),
    )
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", raising=False)
    assert main([family, "--seed", "23", "--nth", str(tick)], shared_cache=False) == 0
    expected = capsys.readouterr().out
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    assert main([family, "--seed", "23", "--nth", str(tick)], shared_cache=False) == 0
    assert capsys.readouterr().out == expected
    assert len(calls) == (tick == 31)
    if calls:
        packed = sum(cell * (radix * radix) ** i for i, cell in enumerate(calls[0]))
        assert packed == _reverse(23, radix)
        assert calls[0][-1] != 0 and calls[0][0] % radix != 0


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_exact_extraction_pair_boundary(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int
) -> None:
    calls: list[bytes] = []

    def batch(cells: bytes, b: int, m: int, pairs: int) -> tuple[bytes, int]:
        calls.append(cells)
        return cells, 0

    monkeypatch.setattr(
        finite_h_runtime,
        "native_module",
        lambda: SimpleNamespace(finite_even_h_batch=batch),
    )
    for seed, width in (
        (radix**64 + 2 * radix**2, 63),
        (radix**63 + 2, 64),
        (radix**64 + 2, 65),
    ):
        before = len(calls)
        first = core.bounded_step(seed, radix, multiplier, 4096)
        result = finite_h_runtime.try_finite_prefix(seed, radix, multiplier, 31, 4096)
        assert result == (first, 1)
        assert len(calls) - before == (width <= 64)
        if width <= 64:
            cells = calls[-1]
            assert len(cells) == (width + 1) // 2
            assert sum(
                cell * (radix * radix) ** i for i, cell in enumerate(cells)
            ) == _reverse(seed, radix)
            if width % 2:
                assert cells[-1] < radix


@pytest.mark.parametrize(
    "seed,radix,multiplier,cap", [(21, 6, 2, 5), (4, 6, 3, 3), (7, 14, 2, 3)]
)
def test_refusal_preserves_first_unsafe_step(
    monkeypatch: pytest.MonkeyPatch, seed: int, radix: int, multiplier: int, cap: int
) -> None:
    # The conservative gate declines here. Compare the actual scalar refusal
    # trace, rather than treating an eventual BudgetExhausted as sufficient.
    traces: list[list[int]] = []
    original = core.bounded_step
    for enabled in (False, True):
        seen: list[int] = []

        def step(
            value: int,
            b: int,
            m: int,
            bits: int,
            seen: list[int] = seen,
            *,
            _observe_digit: Callable[[int], None] | None = None,
        ) -> int:
            seen.append(value)
            return original(value, b, m, bits, _observe_digit=_observe_digit)

        monkeypatch.setattr(core, "bounded_step", step)
        monkeypatch.setattr(
            finite_h_runtime,
            "native_module",
            lambda: pytest.fail("unsafe source admitted"),
        )
        monkeypatch.setenv(
            "NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1" if enabled else "0"
        )
        with pytest.raises(BudgetExhausted):
            core.nth(seed, 31, radix, multiplier, max_steps=31, max_bits=cap)
        traces.append(seen)
    assert traces[0] == traces[1]


@pytest.mark.parametrize(
    "radix,multiplier,cap,failed_tick", [(6, 2, 12, 14), (6, 3, 18, 8), (14, 2, 16, 12)]
)
def test_admitted_batch_then_refusal_at_same_physical_step(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    cap: int,
    failed_tick: int,
) -> None:
    original = core.bounded_step
    traces: list[list[int]] = []
    calls: list[int] = []
    for enabled in (False, True):
        seen: list[int] = []

        def step(
            value: int,
            b: int,
            m: int,
            bits: int,
            seen: list[int] = seen,
            *,
            _observe_digit: Callable[[int], None] | None = None,
        ) -> int:
            seen.append(value)
            return original(value, b, m, bits, _observe_digit=_observe_digit)

        def batch(cells: bytes, b: int, m: int, pairs: int) -> tuple[bytes, int]:
            calls.append(pairs)
            return _oracle_batch(cells, b, m, pairs)

        monkeypatch.setattr(core, "bounded_step", step)
        monkeypatch.setattr(
            finite_h_runtime,
            "native_module",
            lambda: SimpleNamespace(finite_even_h_batch=batch),
        )
        monkeypatch.setenv(
            "NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1" if enabled else "0"
        )
        with pytest.raises(BudgetExhausted):
            # Seed six rejoins the seed-one trajectory after one step,
            # while exercising the generic batch instead of the affine shortcut.
            seed = 6 if multiplier == 3 else 1
            core.nth(seed, 31, radix, multiplier, max_steps=31, max_bits=cap)
        traces.append(seen)
    assert len(traces[0]) == failed_tick
    assert calls == [1]
    assert traces[1] == traces[0][:1] + traces[0][3:]
