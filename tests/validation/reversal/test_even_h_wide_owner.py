"""Source, quota and fallback contracts for the experimental wide issuer."""

from types import SimpleNamespace

import pytest

from number_compiler.api.even_reverse import EvenReverseQuery
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.even_reverse import finite_h_runtime, wide_h_scratch


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_wide_positive_source_and_reservation_release(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int
) -> None:
    seen: list[bytes] = []
    ledgers: list[ResourceLedger] = []

    class TrackingLedger(ResourceLedger):
        def __init__(
            self, max_nodes: int | None = None, max_cache_entries: int | None = None
        ) -> None:
            super().__init__(max_nodes, max_cache_entries)
            ledgers.append(self)

    def wide(cells: bytes, base: int, mul: int, pairs: int) -> tuple[bytes, int]:
        assert (base, mul) == (radix, multiplier)
        assert pairs > 0
        assert ledgers[-1].nodes == wide_h_scratch._WIDE_SCRATCH_NODES
        seen.append(cells)
        return cells, 0

    monkeypatch.setattr(wide_h_scratch, "ResourceLedger", TrackingLedger)
    monkeypatch.setattr(
        finite_h_runtime,
        "native_module",
        lambda: SimpleNamespace(finite_even_h_wide_batch=wide),
    )
    seed = radix**64 + 2
    result = wide_h_scratch.try_wide_prefix(seed, radix, multiplier, 512, 4096, 4096)
    assert result is not None and result[1] == 1
    assert len(seen) == 1 and len(seen[0]) == 33
    assert ledgers[-1].nodes == 0


@pytest.mark.parametrize("budget", [0, 1, wide_h_scratch._WIDE_SCRATCH_NODES - 1])
def test_insufficient_scratch_declines_before_native(
    monkeypatch: pytest.MonkeyPatch, budget: int
) -> None:
    monkeypatch.setattr(
        finite_h_runtime, "native_module", lambda: pytest.fail("native called")
    )
    assert wide_h_scratch.try_wide_prefix(21, 6, 2, 512, 4096, budget) is None


def test_invalid_standalone_scratch_limit() -> None:
    with pytest.raises((TypeError, ValueError)):
        EvenReverseQuery(1, 512, 6, 2, max_scratch_nodes=-1)


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_oversize_and_zero_preserve_exact_fallback(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int
) -> None:
    calls: list[bytes] = []

    def wide(cells: bytes, _base: int, _mul: int, _pairs: int) -> tuple[bytes, int]:
        calls.append(cells)
        return cells, 0

    monkeypatch.setattr(
        finite_h_runtime,
        "native_module",
        lambda: SimpleNamespace(finite_even_h_wide_batch=wide),
    )
    seed = radix**512 + 2
    result = wide_h_scratch.try_wide_prefix(seed, radix, multiplier, 512, 8192, 4096)
    assert result is None  # Oversized source is refused before scalar extraction.
    assert calls == []
    assert wide_h_scratch.try_wide_prefix(0, radix, multiplier, 512, 8192, 4096) is None
    assert calls == []


def test_direct_wide_requires_actual_live_reservation() -> None:
    with pytest.raises(ValueError, match="active scratch reservation"):
        finite_h_runtime.try_finite_prefix(21, 6, 2, 512, 4096, max_cells=256)
    ledger = ResourceLedger(max_nodes=4096)
    owner = ledger.register("insufficient", "finite_chart_scratch")
    with pytest.raises(RuntimeError, match="prior ledger reservation"):
        finite_h_runtime.try_finite_prefix(
            21,
            6,
            2,
            512,
            4096,
            max_cells=256,
            scratch_ledger=ledger,
            scratch_owner=owner,
        )
