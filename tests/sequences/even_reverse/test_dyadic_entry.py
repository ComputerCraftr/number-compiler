"""Authenticated finite carry-free seed-one query with exact fallback."""

import pytest

from number_compiler.api.even_reverse import EvenReverseQuery
from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    rule90_source_window,
)
from number_compiler.sequences.even_reverse import core, dyadic_entry


def _literal(radix: int, tick: int) -> int:
    value = 1
    for _ in range(tick):
        source, reverse = value, 0
        while source:
            source, digit = divmod(source, radix)
            reverse = radix * reverse + digit
        value = 2 * reverse
    return value


@pytest.mark.parametrize("m", (4, 8, 16))
def test_typed_query_uses_bounded_source_for_carry_free_prefix(
    m: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    radix = 2 * ((4**m - 1) // 3)
    window = rule90_source_window
    seen = 0

    def counted(face: MaskedFace, start: int, count: int, *, max_bits: int) -> bytes:
        nonlocal seen
        seen += 1
        return window(face, start, count, max_bits=max_bits)

    def no_steps(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("authenticated prefix replayed a physical step")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    monkeypatch.setattr(dyadic_entry, "rule90_source_window", counted)
    monkeypatch.setattr(core, "bounded_step", no_steps)
    for tick in (1, m, 2 * m - 1, 2 * m):
        query = EvenReverseQuery(1, tick, radix, 2, max_bits=2 * m + 1)
        assert query.value() == _literal(radix, tick) == 1 << tick
    assert seen == 4


def test_other_radices_and_scratch_refusal_use_existing_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    original = core.bounded_step
    steps = 0

    def counted(value: int, radix: int, multiplier: int, max_bits: int) -> int:
        nonlocal steps
        steps += 1
        return original(value, radix, multiplier, max_bits)

    monkeypatch.setattr(core, "bounded_step", counted)
    # m=3 is not dyadic; 172 has the right width but the wrong half-base.
    for radix, scratch in ((42, 4096), (172, 4096), (170, 0)):
        steps = 0
        query = EvenReverseQuery(1, 4, radix, 2, max_bits=32, max_scratch_nodes=scratch)
        assert query.value() == _literal(radix, 4)
        assert steps == 4


def test_source_authentication_precharges_before_large_temporaries(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def blocked(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("source allocated before its budget check")

    monkeypatch.setattr(dyadic_entry, "MaskedFace", blocked)
    assert dyadic_entry.try_dyadic_entry(170, 4, 8, 4096) is None
    assert dyadic_entry.try_dyadic_entry(170, 4, 9, 31) is None


def test_budget_refusal_and_default_path_are_unchanged(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    with pytest.raises(ValueError, match="state bit budget"):
        EvenReverseQuery(1, 8, 170, 2, max_bits=8).value()
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H")
    steps = 0
    original = core.bounded_step

    def counted(value: int, radix: int, multiplier: int, max_bits: int) -> int:
        nonlocal steps
        steps += 1
        return original(value, radix, multiplier, max_bits)

    monkeypatch.setattr(core, "bounded_step", counted)
    assert EvenReverseQuery(1, 8, 170, 2, max_bits=16).value() == 256
    assert steps == 8
