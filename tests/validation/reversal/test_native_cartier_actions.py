"""Native spatial banks honor complete source seams and accounting."""

from __future__ import annotations

import sys

import pytest

from number_compiler.arithmetic.carry.native_reverse_actions import (
    diagonal_endpoint,
    record_macro_work,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import native_reverse as keys


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("center", ("7", "8"))
def test_native_source_action_matches_literal_with_exact_seams(
    multiplier: int, center: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for name in (
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", "0")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        source = "4158" * 600 + center + "5148" * 600
        expected = int(source)
        for _ in range(1024):
            expected = multiplier * int(str(expected)[::-1])
        actual, _, receipt = native.multiply_macro_profiled(source, multiplier, 1024, 3)
        assert actual == str(expected)
        assert receipt[13] > 0 and receipt[14] > 0 and receipt[15] > 0
        ledger = ResourceLedger()
        owner = ledger.register("native-source-action", "scratch")
        try:
            result = diagonal_endpoint(
                ledger,
                owner,
                int(source),
                multiplier,
                1024,
                22000,
                lambda digits, _work: digits,
            )
            assert result == actual
            assert ledger.counters[keys.NATIVE_CARTIER_REGIONS] > 0
            assert ledger.counters[keys.NATIVE_MACRO_BANDS] > 0
        finally:
            ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0
    finally:
        sys.set_int_max_str_digits(previous)


def test_native_work_receipt_rejects_incoherent_or_unbounded_work() -> None:
    ledger = ResourceLedger()
    for receipt in ((0,) * 11 + (1, 0, 0, 0, 0, 0), (1,) * 17):
        with pytest.raises(RuntimeError, match="native macro"):
            record_macro_work(ledger, receipt, 0)


def test_native_reflected_consumer_uses_source_checked_port(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    pytest.importorskip("number_compiler.kernels._reflected_multiply")
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.sequences.double_reverse.temporal_carry_spacetime import (
        try_native_reflected_endpoint,
    )

    for name in (
        "NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY",
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", "0")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    ledger = ResourceLedger()
    scratch = ledger.register("native-reflected", "scratch")
    arena = LedgerSLPArena(ledger, "native-reflected", "source")
    try:
        root = arena.concat_many(
            (
                arena.word((1, 7)),
                arena.repeat(arena.word((4, 1, 5, 8)), 1024),
                arena.word((8, 8)),
            )
        )
        expected = int("17" + "4158" * 1024 + "88")
        for _ in range(1024):
            expected = 2 * int(str(expected)[::-1])
        result = try_native_reflected_endpoint(arena, root, 512, 0, scratch)
        assert result is not None
        assert "".join(map(str, arena.materialize(result))) == str(expected)
        assert ledger.counters[keys.NATIVE_CARTIER_REGIONS] == 1
    finally:
        arena.dispose()
        ledger.mark_disposed(scratch)
        sys.set_int_max_str_digits(previous)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_nonclosing_source_uses_exact_native_fallback(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for name in (
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        source = "1234567890" * 512 + "1"
        actual, _, receipt = native.multiply_macro_profiled(source, multiplier, 1024, 3)
        assert receipt[11] > 0 and receipt[13] == 0
        expected = int(source)
        for _ in range(1024):
            expected = multiplier * int(str(expected)[::-1])
        assert actual == str(expected)
    finally:
        sys.set_int_max_str_digits(previous)
