"""The tentative native ring default keeps an exact, narrow admission boundary."""

from __future__ import annotations

import platform
import sys
from collections.abc import Callable
from types import SimpleNamespace
from typing import cast

import pytest

import number_compiler.kernels as kernels
from number_compiler.arithmetic.carry import reflected_h_periodic, reflected_h_power
from number_compiler.resources.ledger import ResourceLedger
from tests.support.private_attributes import private_test_attribute


def _ring_stub(*_args: object) -> None:
    raise AssertionError("admission cannot execute the ring")


def _constant_parts(_cells: tuple[int, ...]) -> tuple[int, int, int]:
    return 0, 0, 1


@pytest.fixture
def ring_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    for key in (
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE",
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5",
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
    ):
        monkeypatch.delenv(key, raising=False)
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(platform, "machine", lambda: "arm64")
    module = SimpleNamespace(periodic_h_batch=_ring_stub, periodic_h_edges=_ring_stub)
    monkeypatch.setattr(kernels, "reflected_multiply_module", lambda: module)


def test_candidate_scope_and_explicit_disable(
    monkeypatch: pytest.MonkeyPatch, ring_environment: None
) -> None:
    inside = 1 << 400_000
    admit = cast(
        Callable[[int, int, int], bool],
        private_test_attribute(reflected_h_power, "_measured_five_ring_default"),
    )
    assert admit(inside, 1793, 5)
    assert admit(inside, 2049, 5)
    assert not admit(inside, 1792, 5)
    assert not admit(inside, 2050, 5)
    assert not admit(1 << 399_998, 1793, 5)
    assert not admit(inside, 1793, 2)
    assert reflected_h_periodic.periodic_kernels(5, auto=True) is not None
    for key in (
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE",
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5",
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
    ):
        with monkeypatch.context() as scoped:
            scoped.setenv(key, "0")
            assert reflected_h_periodic.periodic_kernels(5, auto=True) is None
    monkeypatch.setattr(kernels, "reflected_multiply_module", lambda: None)
    assert reflected_h_periodic.periodic_kernels(5, auto=True) is None


def test_default_admission_preserves_work_and_budget(
    monkeypatch: pytest.MonkeyPatch, ring_environment: None
) -> None:
    seed = 1 << 400_000
    ledger = ResourceLedger()
    owner = ledger.register("ring-default-test", "scratch")

    def possible(*_args: int) -> bool:
        return True

    def inlet(*_args: int) -> tuple[tuple[int, ...], int]:
        return (12,) * 1024, 896

    monkeypatch.setattr(reflected_h_power, "may_have_small_period", possible)
    monkeypatch.setattr(
        reflected_h_power,
        "_admit_padded_h_inlet",
        inlet,
    )
    monkeypatch.setattr(reflected_h_power, "periodic_cell_parts", _constant_parts)
    try:
        assert reflected_h_power.native_periodic_source_enabled(
            seed, 1793, 5, 500_000, ledger, owner
        )
        assert ledger.account_usage(owner) == (0, 0)
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE", "0")
        assert not reflected_h_power.native_periodic_source_enabled(
            seed, 1793, 5, 500_000, ledger, owner
        )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)


def test_dense_auto_rejects_before_inlet_but_explicit_does_not(
    monkeypatch: pytest.MonkeyPatch, ring_environment: None
) -> None:
    import hashlib

    dense = int.from_bytes(
        hashlib.shake_256(b"ring-default-dense").digest(51_000), "big"
    )
    ledger = ResourceLedger()
    owner = ledger.register("ring-dense-prefilter", "scratch")
    calls: list[int] = []

    def inlet(*_args: int) -> tuple[tuple[int, ...], int]:
        calls.append(1)
        return (12,) * 1024, 896

    monkeypatch.setattr(reflected_h_power, "_admit_padded_h_inlet", inlet)
    monkeypatch.setattr(reflected_h_power, "periodic_cell_parts", _constant_parts)
    try:
        assert not reflected_h_power.native_periodic_source_enabled(
            dense, 2049, 5, 500_000, ledger, owner
        )
        assert not calls
        for key in (
            "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE",
            "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5",
            "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        ):
            monkeypatch.setenv(key, "1")
        assert reflected_h_power.native_periodic_source_enabled(
            dense, 2049, 5, 500_000, ledger, owner
        )
        assert len(calls) == 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)


def test_default_source_classification_has_bounded_ledger_work(
    monkeypatch: pytest.MonkeyPatch, ring_environment: None
) -> None:
    """The real source classifier releases reservations for periodic and dense inputs."""
    import hashlib

    unit = (10**8 - 1) // 137
    repeated = unit * ((10 ** (8 * 16_385) - 1) // (10**8 - 1))
    dense = int.from_bytes(
        hashlib.shake_256(b"ring-default-dense").digest(51_000), "big"
    )
    assert repeated.bit_length() >= 400_000
    assert dense.bit_length() >= 400_000
    ledger = ResourceLedger()
    owner = ledger.register("ring-default-source", "scratch")
    loads: list[int] = []
    module = SimpleNamespace(periodic_h_batch=_ring_stub, periodic_h_edges=_ring_stub)

    def load() -> SimpleNamespace:
        loads.append(1)
        return module

    monkeypatch.setattr(kernels, "reflected_multiply_module", load)
    inlet = cast(
        Callable[..., tuple[tuple[int, ...], int]],
        private_test_attribute(reflected_h_power, "_admit_padded_h_inlet"),
    )
    acquired: list[int] = []

    def measure_inlet(*args: int) -> tuple[tuple[int, ...], int]:
        cells, horizon = inlet(*args)
        acquired.append(len(cells))
        return cells, horizon

    monkeypatch.setattr(reflected_h_power, "_admit_padded_h_inlet", measure_inlet)
    try:
        # Same-size dense input fails the measured source prefilter without
        # loading native code; the periodic source reaches the real inlet.
        assert not reflected_h_power.native_periodic_source_enabled(
            dense, 2049, 5, 500_000, ledger, owner
        )
        assert not loads and not acquired
        assert ledger.peak_entries == ledger.peak_nodes == 0
        assert ledger.account_usage(owner) == (0, 0)
        assert reflected_h_power.native_periodic_source_enabled(
            repeated, 2049, 5, 500_000, ledger, owner
        )
        assert len(loads) == 1 and len(acquired) == 1 and acquired[0] > 2049
        assert ledger.peak_entries >= acquired[0] and ledger.peak_nodes >= acquired[0]
        assert ledger.account_usage(owner) == (0, 0)
        assert not reflected_h_power.native_periodic_source_enabled(
            repeated, 2049, 5, 10_000, ledger, owner
        )
        assert len(loads) == len(acquired) == 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
