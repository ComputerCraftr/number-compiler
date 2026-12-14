"""Only the checked even rail may lend its packed inlet to the clipped atlas."""

from collections.abc import Callable
from importlib import import_module
from typing import cast

import pytest

from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    C0PointedDemand,
    C0PointedOwner,
    PackedC0Point,
)
from tests.support.private_attributes import private_test_attribute

pytestmark = pytest.mark.validation


def test_clipped_owner_budget_and_publication(monkeypatch: pytest.MonkeyPatch) -> None:
    module = import_module("number_compiler.kernels._reflected_multiply")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_C0_CLIPPED_ATLAS", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1")
    source = C0PointedOwner(
        C0PointedDemand(1, 8710, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    window = (412, 416)
    assert source.acquire_rail(9968, C0_CELL_CAP, window=window) is not None
    get = cast(
        Callable[[], PackedC0Point], private_test_attribute(source, "_checked_cached")
    )
    point = get()
    checked = point.returned
    assert checked is not None
    ledger = source.ledger
    live = (ledger.entries, ledger.nodes)
    real = module.clipped_reflected
    seen: list[int] = []

    def borrowed(data: bytes, offset: int, start: int, cap: int) -> object:
        assert data is point.aperture.packed_digits
        assert ledger.nodes > live[1] and ledger.entries > live[0]
        seen.append(offset)
        return real(data, offset, start, cap)

    monkeypatch.setattr(module, "clipped_reflected", borrowed)
    # One fewer cell than the clipped charge still admits the cheaper sweep.
    tick = 8710 + 1728
    required = 863 * 869
    fallback = source.acquire_rail(tick, required - 1, window=window)
    assert fallback is not None and not seen
    assert source.acquire_rail(tick, 0, window=window) is None
    got = source.acquire_rail(tick, required, window=window)
    assert got is not None and got.cells == required and seen == [0]
    assert (got.current, got.previous, got.units, got.prior_units) == (
        fallback.current,
        fallback.previous,
        fallback.units,
        fallback.prior_units,
    )
    assert (ledger.entries, ledger.nodes) == live
    assert collect_ledger_metrics(ledger).resource_audit_complete

    def revoked(*args: object) -> object:
        result = real(*args)
        object.__setattr__(checked, "quiet_first", 0)
        return result

    monkeypatch.setattr(module, "clipped_reflected", revoked)
    with pytest.raises(ValueError, match="stale or altered"):
        source.acquire_rail(tick, required, window=window)
    assert (ledger.entries, ledger.nodes) == live
    assert ledger.counters["double_reverse_c0_clipped_calls"] == 1
    with pytest.raises(ValueError, match="stale or altered"):
        source.acquire_rail(tick, required, window=window)


def test_default_budget_keeps_checked_sweep(monkeypatch: pytest.MonkeyPatch) -> None:
    module = import_module("number_compiler.kernels._reflected_multiply")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_C0_CLIPPED_ATLAS", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1")

    def blocked(*args: object) -> None:
        raise AssertionError("two retained inlets and scratch exceed the joined cap")

    monkeypatch.setattr(module, "clipped_reflected", blocked)
    source = C0PointedOwner(
        C0PointedDemand(1, 8710, 0, 4096, 4096),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    for tick in (9968, 9970):
        assert source.acquire_rail(tick, C0_CELL_CAP, window=(413, 416)) is not None
    assert source.ledger.counters["double_reverse_c0_native_residuals"] == 1
