"""Source ownership, budgets and rollback for optional Q19 edge receipts."""

from __future__ import annotations

from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.process_cache import CacheLease, ProcessCache
from number_compiler.sequences.reverse_add.admission import q19_edge_checkpoint
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


@pytest.fixture(autouse=True)
def measured_edge_platform(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        q19_edge_checkpoint, "decimal_edge_platform_supported", lambda: True
    )


def _physical(value: int, steps: int) -> int:
    for _ in range(steps):
        value += int(str(value)[::-1])
    return value


def test_edge_receipt_rechecks_owner_and_publishes_after_success(
    monkeypatch: pytest.MonkeyPatch, isolated_process_cache: ProcessCache
) -> None:
    seed = int("1" * 700)
    target = str(_physical(seed, 64))
    calls = 0

    def exact_stub(
        high: bytes, low: bytes, width: int, ticks: int, multiplier: int, cap: int
    ) -> tuple[bytes, bytes, int, int]:
        nonlocal calls
        calls += 1
        assert len(high) == len(low) == 256 and width == 700
        assert ticks == 64 and multiplier == 1 and cap == width + ticks
        return (
            bytes(map(int, target[:192])),
            bytes(map(int, target[-1:-193:-1])),
            len(target),
            192,
        )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")
    monkeypatch.setattr(q19_edge_checkpoint, "decimal_edge_kernel", lambda: exact_stub)
    term = ReverseAddPoweredTerm(seed, 64, shared_cache=True)
    failure = OSError("receipt publication failed")
    with (
        patch.object(CacheLease, "put_issued_batch", side_effect=failure),
        pytest.raises(OSError, match="receipt publication failed"),
    ):
        term.observe_boundary_macro()
    assert isolated_process_cache.stats().entries == 0
    result = term.observe_boundary_macro()
    assert calls == 2
    assert (result.target_width, result.prefix, result.suffix) == (
        len(target),
        target[:2],
        target[-2:],
    )
    assert isolated_process_cache.stats().entries == 1
    assert term.observe_boundary_macro() == result
    assert calls == 2
    term.seed += 1
    with pytest.raises(ValueError, match="binding changed"):
        term.observe_boundary_macro()


def test_refused_edge_work_is_charged_before_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int("1" * 700)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")

    def refuse(
        _high: bytes, _low: bytes, _width: int, _ticks: int, _m: int, _cap: int
    ) -> tuple[None, None, int, int]:
        return None, None, 0, 128

    monkeypatch.setattr(q19_edge_checkpoint, "decimal_edge_kernel", lambda: refuse)
    term = ReverseAddPoweredTerm(seed, 64)
    result = term.observe_boundary_macro()
    assert result.status in ("available", "unavailable")
    assert term.resource_ledger.counters["reverse_quotient_q19_edge_cells"] == 128
    assert term.resource_ledger.counters["reverse_quotient_q19_edge_native_calls"] == 1


def test_optional_lease_capacity_refuses_to_existing_path(
    monkeypatch: pytest.MonkeyPatch, isolated_process_cache: ProcessCache
) -> None:
    seed = int("1" * 512)
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", raising=False)
    expected = ReverseAddPoweredTerm(seed, 32).observe_boundary_macro()
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")
    monkeypatch.setattr(q19_edge_checkpoint, "decimal_edge_kernel", lambda: object())
    # Reach lease acquisition while leaving the normal relation budget unchanged.
    with patch.object(q19_edge_checkpoint, "get_process_cache") as cache:
        cache.return_value.acquire.side_effect = BlockContextBudgetExceeded("capacity")
        term = ReverseAddPoweredTerm(seed, 32, shared_cache=True)
        result = term.observe_boundary_macro()
    assert result == expected
    assert (
        term.resource_ledger.counters.get("reverse_quotient_q19_edge_native_calls", 0)
        == 0
    )


def test_equal_inward_ports_refuse_without_publishing_partial_edges(
    monkeypatch: pytest.MonkeyPatch, isolated_process_cache: ProcessCache
) -> None:
    seed = int("4" * 350 + "5" * 350)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")

    def refuse_eq(
        high: bytes, low: bytes, _width: int, _ticks: int, _m: int, _cap: int
    ) -> tuple[None, None, int, int]:
        assert all(a + b == 9 for a, b in zip(high, low, strict=True))
        return None, None, 0, 0

    monkeypatch.setattr(q19_edge_checkpoint, "decimal_edge_kernel", lambda: refuse_eq)
    result = ReverseAddPoweredTerm(seed, 64, shared_cache=True).observe_boundary_macro()
    assert result.status in ("available", "unavailable")
    assert isolated_process_cache.stats().entries == 0


def test_evicted_source_receipt_is_reacquired(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int("1" * 700)
    target = str(_physical(seed, 64))
    cache = ProcessCache(max_entries=3, max_bytes=100_000)
    calls = 0

    def exact_stub(
        _high: bytes, _low: bytes, _width: int, ticks: int, _m: int, _cap: int
    ) -> tuple[bytes, bytes, int, int]:
        nonlocal calls
        calls += 1
        assert ticks == 64
        return (
            bytes(map(int, target[:192])),
            bytes(map(int, target[-1:-193:-1])),
            len(target),
            192,
        )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", "1")
    monkeypatch.setattr(q19_edge_checkpoint, "decimal_edge_kernel", lambda: exact_stub)
    monkeypatch.setattr(q19_edge_checkpoint, "get_process_cache", lambda: cache)
    expected = ReverseAddPoweredTerm(
        seed, 64, shared_cache=True
    ).observe_boundary_macro()
    with cache.acquire("test", "other", (1,)) as lease:
        lease.put(("entry",), (1,))
    again = ReverseAddPoweredTerm(seed, 64, shared_cache=True).observe_boundary_macro()
    assert again == expected
    assert calls == 2
