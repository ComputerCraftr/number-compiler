"""Native threefold query must retain source, cost and refusal boundaries."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler import NumberCompiler, kernels
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed


def _query(work: int, bits: int = 4096) -> object:
    return (
        NumberCompiler(shared_cache=False)
        .xor_real(Fraction(1, 7), 3, max_work=work, max_state_bits=bits)
        .high_support()
    )


@pytest.mark.requires_native
def test_three_native_exact_preflight_edges_and_source_cost(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = _query(40_170)
    calls: list[tuple[int, ...]] = []

    def counted(*args: int) -> object:
        calls.append(args)
        return kernel(*args)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=counted),
    )
    assert _query(40_169) == expected
    assert calls == []
    assert _query(40_170) == expected
    assert len(calls) == 1 and calls[0][-1] == 3
    calls.clear()
    assert _query(40_170, bits=127) == expected
    with pytest.raises(BudgetExhausted):
        _query(40_170, bits=8)
    assert calls == []


@pytest.mark.parametrize("source", (Fraction(1, 3), Fraction(2, 3)))
def test_three_exceptional_cycle_precedes_native_source_acquisition(
    source: Fraction, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("exceptional source reached native resolver")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(ValueError, match="two-sided phase"):
        NumberCompiler(shared_cache=False).xor_real(source, 3).high_support()


@pytest.mark.parametrize("source", (RootSeed(2, Fraction(2)), PiOffset(120)))
def test_three_open_sources_do_not_enter_rational_native_descriptor(
    source: RootSeed | PiOffset, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("non-rational source reached native resolver")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    result = NumberCompiler(shared_cache=False).xor_real(source, 3).high_support()
    assert result.floor_value is not None


def test_three_tight_work_refusal_matches_original_before_native_admission(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    low, high = 1, 40_169
    while high - low > 1:
        mid = (low + high) // 2
        try:
            _query(mid)
        except BudgetExhausted:
            low = mid
        else:
            high = mid
    assert high < 40_170
    expected = _query(high)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("tight budget reached native resolution")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(BudgetExhausted):
        _query(high - 1)
    assert _query(high) == expected
