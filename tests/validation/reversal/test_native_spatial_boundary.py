"""Canonical D4 owners on the production diagonal wavefront."""

from __future__ import annotations

import sys

import pytest

from number_compiler.arithmetic.carry.native_reverse_actions import (
    DiagonalWork,
    diagonal_endpoint,
)
from number_compiler.arithmetic.carry.rev10_macro_receipt import (
    record_macro_work,
    rev10_scratch_slots,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import native_reverse as keys


def literal(seed: str, multiplier: int, ticks: int) -> str:
    value = int(seed)
    for _ in range(ticks):
        value = multiplier * int(str(value)[::-1])
    return str(value)


@pytest.mark.parametrize("multiplier", (2, 5))
def test_short_source_keeps_cheaper_exact_diagonal(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.setenv("NUMBER_COMPILER_REV10_MACRO", "0")
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REV10_SPATIAL", raising=False)
    ordinary, _, receipt = native.multiply_macro_profiled("1960", multiplier, 1027, 5)
    assert not any(receipt[21:])
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_SPATIAL", "1")
    spatial, _, receipt = native.multiply_macro_profiled("1960", multiplier, 1027, 5)
    assert ordinary == spatial == literal("1960", multiplier, 1027)
    assert receipt[21] > 0


@pytest.mark.parametrize("side", (5, 6, 7))
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("capacity", (1, 32, 8192))
def test_spatial_capacity_and_caller(
    side: int, multiplier: int, capacity: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.setenv("NUMBER_COMPILER_REV10_MACRO", "0")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_SPATIAL", "1")
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", raising=False)
    monkeypatch.setenv("NUMBER_COMPILER_REV10_MEMO_CAPACITY", str(capacity))
    source, ticks = "1960", 1027
    expected = literal(source, multiplier, ticks)
    actual, work, receipt = native.multiply_macro_profiled(
        source, multiplier, ticks, side
    )
    roots, root_hits, hits, joins, leaves, owners, aliases, refusals, size = receipt[
        21:
    ]
    assert actual == expected and roots == work[0]
    assert root_hits <= hits and joins > 0 and leaves > 0
    assert owners + refusals == joins and aliases <= capacity
    assert size <= work[5]
    if capacity == 1:
        assert owners == aliases == 0 and refusals == joins
    ledger = ResourceLedger()
    owner = ledger.register("spatial receiver", "scratch")
    try:

        def receive(digits: str, counters: DiagonalWork) -> str:
            assert ledger.nodes >= counters.table_bytes
            return digits

        assert (
            diagonal_endpoint(
                ledger,
                owner,
                int(source),
                multiplier,
                ticks,
                100000,
                receive,
                tile_side=side,
            )
            == actual
        )
        assert ledger.counters[keys.NATIVE_SPATIAL_ROOTS] == roots
        assert ledger.counters[keys.NATIVE_SPATIAL_BYTES] == size
        assert ledger.nodes == ledger.entries == 0
        invalid = list(receipt)
        invalid[22] = roots + 1
        bad = ResourceLedger()
        with pytest.raises(RuntimeError, match="spatial action receipt"):
            record_macro_work(
                bad, tuple(invalid), rev10_scratch_slots(len(source), ticks, side)
            )
        assert not bad.counters
    finally:
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("side", (5, 6, 7))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_spatial_and_cartier_same_wave(
    side: int, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_SPATIAL", "1")
    for name in (
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_ENABLE_REV10_FRONT",
        "NUMBER_COMPILER_REV10_MEMO_CAPACITY",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.delenv(name, raising=False)
    source = "73" + "4158" * 600 + "71304" + "5148" * 600 + "8"
    ticks = 1027
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        monkeypatch.setenv("NUMBER_COMPILER_REV10_MACRO", "0")
        expected, disabled_work, _ = native.multiply_macro_profiled(
            source, multiplier, ticks, side
        )
        monkeypatch.delenv("NUMBER_COMPILER_REV10_MACRO")
        actual, work, receipt = native.multiply_macro_profiled(
            source, multiplier, ticks, side
        )
        assert actual == expected == literal(source, multiplier, ticks)
        assert receipt[13] == 2 and receipt[21] == work[0] > 0
        assert work[0] + receipt[16] == disabled_work[0]
        assert work[3] == 0
        ledger = ResourceLedger()
        owner = ledger.register("joined spatial receiver", "scratch")
        try:
            assert (
                diagonal_endpoint(
                    ledger,
                    owner,
                    int(source),
                    multiplier,
                    ticks,
                    100000,
                    lambda digits, _: digits,
                    tile_side=side,
                )
                == actual
            )
            assert ledger.counters[keys.NATIVE_CARTIER_REGIONS] == 2
            assert ledger.counters[keys.NATIVE_SPATIAL_ROOTS] == work[0]
            assert ledger.nodes == ledger.entries == 0
        finally:
            ledger.mark_disposed(owner)
    finally:
        sys.set_int_max_str_digits(old)
