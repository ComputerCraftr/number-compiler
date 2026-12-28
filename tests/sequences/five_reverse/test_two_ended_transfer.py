"""Source-owned two-ended five-reversal transfers and checkpoint reuse."""

from __future__ import annotations

import platform
import sys

import pytest

import number_compiler.kernels as kernels
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import OwnedMemo
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.five_reverse import two_ended
from number_compiler.sequences.five_reverse.ports import FiveBorderPort
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_linux_edges_require_opt_in_and_keep_other_platform_guards(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    marker = object()
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(platform, "machine", lambda: "x86_64")
    monkeypatch.setattr(kernels, "decimal_edge_kernel", lambda: marker)
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", raising=False)
    assert not kernels.decimal_edge_platform_supported()
    assert kernels.reflected_decimal_edge_kernel() is None
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    assert kernels.reflected_decimal_edge_kernel() is marker
    monkeypatch.setattr(kernels, "decimal_edge_kernel", lambda: None)
    assert kernels.reflected_decimal_edge_kernel() is None


def _literal(value: int, steps: int) -> int:
    for _ in range(steps):
        value = 5 * int(str(value)[::-1])
    return value


def _port(value: int) -> FiveBorderPort:
    digits = str(value)
    return FiveBorderPort(
        len(digits),
        tuple(map(int, digits[:3])),
        tuple(map(int, str(value % 1000)[::-1])),
        value % 45,
    )


def test_same_source_advances_a_checked_two_ended_checkpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    seed = int("31415926" * 90)
    physical = seed
    advanced_ticks = 0

    def native(
        high: bytes, low: bytes, width: int, ticks: int, multiplier: int, max_width: int
    ) -> tuple[bytes | None, bytes | None, int, int]:
        nonlocal physical, advanced_ticks
        assert multiplier == 5 and ticks > 0
        current = str(physical)
        assert width == len(current)
        assert high == bytes(map(int, current[: len(high)]))
        assert low == bytes(map(int, current[-len(low) :][::-1]))
        count = len(high)
        cells = 0
        for _ in range(ticks):
            zeros = len(current) - len(current.rstrip("0"))
            count -= zeros + 1
            physical = 5 * int(current[::-1])
            current = str(physical)
            assert len(current) <= max_width and 2 * count <= len(current)
            cells += 2 * count
        advanced_ticks += ticks
        return (
            bytes(map(int, current[:count])),
            bytes(map(int, current[-count:][::-1])),
            len(current),
            cells,
        )

    monkeypatch.setattr(two_ended, "reflected_decimal_edge_kernel", lambda: native)
    with FiveReverseTerm(seed, 32, max_steps=128, max_state_bits=4096) as term:
        counters = term.resource_ledger.counters
        first = term.source_transfer(16)
        assert 0 < advanced_ticks <= 48
        initial = _literal(seed, 32)
        assert first.initial_port == _port(initial)
        assert first.terminal_port == _port(_literal(seed, 48))
        assert counters["five_reverse_two_end_publications"] > 0
        source_digits = counters["five_reverse_two_end_source_digits"]
        cells = counters["five_reverse_two_end_cells"]
        assert source_digits > 0 and cells > 0

        def forbid_native() -> None:
            pytest.fail("a resident edge transfer consulted the native backend")

        first_ticks = advanced_ticks
        with monkeypatch.context() as warm:
            warm.setattr(two_ended, "reflected_decimal_edge_kernel", forbid_native)
            assert term.source_transfer(16) == first
        assert counters["five_reverse_two_end_reuses"] > 0
        assert counters["five_reverse_two_end_cells"] == cells
        assert advanced_ticks == first_ticks

        longer = term.source_transfer(17)
        assert advanced_ticks - first_ticks <= 1
        assert longer.initial_port == first.initial_port
        assert longer.terminal_port == _port(_literal(seed, 49))
        assert counters["five_reverse_two_end_source_digits"] == source_digits
        original_digits = str(initial)
        positions = (
            0,
            1,
            2,
            len(original_digits) - 3,
            len(original_digits) - 1,
            len(original_digits),
        )
        before_cells = counters["five_reverse_two_end_cells"]

        def forbidden_endpoint(_self: FiveReverseTerm) -> int:
            raise AssertionError("issued border opened the complete endpoint")

        with monkeypatch.context() as guarded:
            guarded.setattr(FiveReverseTerm, "_endpoint_value", forbidden_endpoint)
            for position in positions:
                expected = (
                    int(original_digits[-1 - position])
                    if position < len(original_digits)
                    else 0
                )
                assert term.digit(position) == expected
        assert counters["five_reverse_two_end_cells"] == before_cells
        assert counters["five_reverse_two_end_digit_hits"] == len(positions)
        clean = collect_ledger_metrics(term.resource_ledger, audit_payloads=True)
        assert clean.resource_audit_complete == 1
        assert clean.forbidden_future_payloads == 0
        checkpoint = next(
            value
            for _, value in term.resource_ledger.iter_payloads()
            if isinstance(value, two_ended.FiveEdgeCheckpoint)
        )
        original = checkpoint.width
        object.__setattr__(checkpoint, "width", original + 1)
        try:
            damaged = collect_ledger_metrics(term.resource_ledger, audit_payloads=True)
            assert damaged.forbidden_future_payloads is not None
            assert damaged.forbidden_future_payloads > 0
            with monkeypatch.context() as damaged_backend:
                damaged_backend.setattr(
                    two_ended, "reflected_decimal_edge_kernel", forbid_native
                )
                with pytest.raises(ValueError, match="stale or foreign"):
                    term.source_transfer(17)
            with pytest.raises(ValueError, match="stale or foreign"):
                term.digit(0)
        finally:
            object.__setattr__(checkpoint, "width", original)
        physical = seed
        before_ticks = advanced_ticks
        assert term.source_transfer(16) == first
        assert advanced_ticks - before_ticks <= 48
        before_ticks = advanced_ticks
        assert term.source_transfer(17) == longer
        assert advanced_ticks == before_ticks
        physical = _literal(seed, 49)
        before = (term.resource_ledger.entries, term.resource_ledger.nodes)

        def failed_publication(*_args: object, **_kwargs: object) -> None:
            raise RuntimeError("injected edge publication failure")

        with monkeypatch.context() as fault:
            fault.setattr(OwnedMemo, "__setitem__", failed_publication)
            with pytest.raises(RuntimeError, match="edge publication failure"):
                term.source_transfer(18)
        assert (term.resource_ledger.entries, term.resource_ledger.nodes) == before
        assert advanced_ticks - before_ticks <= 1
        before_ticks = advanced_ticks
        assert term.source_transfer(17) == longer
        assert advanced_ticks == before_ticks
        term.seed += 1
        with pytest.raises(ValueError, match="source/action binding changed"):
            term.source_transfer(17)
        term.seed -= 1
        with monkeypatch.context() as issued:
            issued.setattr(FiveReverseTerm, "_endpoint_value", forbidden_endpoint)
            assert term.digit(3) == int(original_digits[-4])
        assert counters["five_reverse_issued_h_band_hits"] == 1
        assert counters["five_reverse_issued_h_band_work"] > 0
        assert counters.get("five_reverse_endpoint_publications", 0) == 0
        with monkeypatch.context() as fallback:
            fallback.delenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS")
            assert term.digit(3) == int(original_digits[-4])
        assert counters["five_reverse_endpoint_publications"] == 1
        assert counters["five_reverse_issued_h_band_hits"] == 1


def test_two_ended_revalidates_source_and_falls_back_on_missing_kernel(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    monkeypatch.setattr(two_ended, "reflected_decimal_edge_kernel", lambda: None)
    seed = int("31415926" * 90)
    with FiveReverseTerm(seed, 32, max_steps=32, max_state_bits=4096) as term:
        result = term.source_transfer(0)
        assert result.initial_port == _port(_literal(seed, 32))
        assert term.resource_ledger.counters.get("five_reverse_two_end_cells", 0) == 0
        term.max_state_bits = 4095
        with pytest.raises(ValueError, match="binding changed"):
            term.source_transfer(0)


def test_two_ended_does_not_bypass_step_budget(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    with FiveReverseTerm(1, 32, max_steps=32) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="remaining step budget"):
            term.source_transfer(1)


@pytest.mark.parametrize("kind", ["work", "digit", "leading"])
def test_two_ended_rejects_invalid_native_geometry_and_work(
    monkeypatch: pytest.MonkeyPatch, kind: str
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")

    def corrupt(
        high: bytes, low: bytes, width: int, ticks: int, multiplier: int, max_width: int
    ) -> tuple[bytes | None, bytes | None, int, int]:
        del multiplier, max_width
        if kind == "work":
            return high, low, width, 2 * len(high) * ticks + 1
        if kind == "digit":
            return high[:-1] + b"\x0a", low, width, 1
        return b"\x00" + high[1:], low, width, 1

    monkeypatch.setattr(two_ended, "reflected_decimal_edge_kernel", lambda: corrupt)
    with FiveReverseTerm(
        int("31415926" * 90), 32, max_steps=128, max_state_bits=4096
    ) as term:
        with pytest.raises(ValueError, match="invalid (work|decimal edge)"):
            term.source_transfer(16)


def test_completed_endpoint_does_not_open_another_source_checkpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int("31415926" * 90)
    with FiveReverseTerm(seed, 32, max_steps=32, max_state_bits=4096) as term:
        term.materialize(max_bits=4096)
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")

        def forbidden() -> None:
            raise AssertionError("already-issued endpoint reopened source edges")

        monkeypatch.setattr(two_ended, "reflected_decimal_edge_kernel", forbidden)
        packet = term.source_transfer(0)
        assert packet.initial_port == packet.terminal_port
