"""Owned scratch is released without altering foreign traceback frames."""

from collections.abc import Generator
from types import SimpleNamespace
from weakref import ref

import pytest

from number_compiler.arithmetic.fields.radix import iter_digits_lsd as original_digits
from number_compiler.resources import ledger as ledger_module
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.even_reverse import (
    core,
    finite_h_runtime,
    finite_source,
    wide_h_scratch,
)


class _TrackingBuffer(bytearray):
    def __init__(self) -> None:
        super().__init__()
        _BUFFERS.append(self)


_BUFFERS: list[_TrackingBuffer] = []


def _track_buffer(monkeypatch: pytest.MonkeyPatch) -> None:
    _BUFFERS.clear()
    monkeypatch.setattr(finite_source, "bytearray", _TrackingBuffer, raising=False)


def test_digit_failure_closes_source_and_clears_owned_buffer_before_release(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Marker(Exception):
        pass

    marker = Marker("digit failure")
    closed = False
    releases: list[tuple[bool, int]] = []
    original_product = core.bounded_product
    products = 0

    class TrackingLedger(ResourceLedger):
        def release(self, owner: int, entries: int = 0, nodes: int = 0) -> None:
            releases.append((closed, len(_BUFFERS[-1])))
            super().release(owner, entries, nodes)

    def tracked(value: int, radix: int) -> Generator[int, None, None]:
        nonlocal closed
        try:
            yield from original_digits(value, radix)
        finally:
            closed = True

    def fail_product(left: int, right: int, addend: int, bits: int) -> int:
        nonlocal products
        products += 1
        if products == 2:
            raise marker
        return original_product(left, right, addend, bits)

    native = SimpleNamespace(
        finite_even_h_wide_batch=lambda *_: pytest.fail("native called")
    )
    _track_buffer(monkeypatch)
    monkeypatch.setattr(ledger_module, "ResourceLedger", TrackingLedger)
    monkeypatch.setattr(core, "iter_digits_lsd", tracked)
    monkeypatch.setattr(core, "bounded_product", fail_product)
    monkeypatch.setattr(finite_h_runtime, "native_module", lambda: native)
    monkeypatch.setattr(wide_h_scratch, "native_module", lambda: native)
    with pytest.raises(Marker) as caught:
        wide_h_scratch.try_wide_prefix(21, 6, 2, 512, 4096, 4096)
    assert caught.value is marker
    assert releases == [(True, 0)]
    assert not _BUFFERS[-1]


def test_native_failure_keeps_external_frame_and_drops_owned_admission(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Marker(Exception):
        pass

    class Payload:
        pass

    class Admission:
        def __init__(self, first: int, cells: bytes | None) -> None:
            self.first = first
            self.cells = cells

    marker = Marker("native failure")
    witness: list[ref[Payload]] = []
    admissions: list[ref[Admission]] = []
    ledgers: list[ResourceLedger] = []
    original_admit = finite_source.admit_finite_radix_source

    class TrackingLedger(ResourceLedger):
        def __init__(
            self, max_nodes: int | None = None, max_cache_entries: int | None = None
        ) -> None:
            super().__init__(max_nodes, max_cache_entries)
            ledgers.append(self)

    def capture_admit(*args: object, **kwargs: object) -> Admission:
        # This is an observation wrapper only; production admission stays the owner.
        real = original_admit(*args, **kwargs)  # type: ignore[arg-type]
        wrapped = Admission(real.first, real.cells)
        admissions.append(ref(wrapped))
        return wrapped

    def broken(
        cells: bytes, _radix: int, _multiplier: int, _pairs: int
    ) -> tuple[bytes, int]:
        assert cells
        payload = Payload()
        witness.append(ref(payload))
        raise marker

    native = SimpleNamespace(finite_even_h_wide_batch=broken)
    _track_buffer(monkeypatch)
    monkeypatch.setattr(ledger_module, "ResourceLedger", TrackingLedger)
    monkeypatch.setattr(finite_source, "admit_finite_radix_source", capture_admit)
    monkeypatch.setattr(finite_h_runtime, "native_module", lambda: native)
    monkeypatch.setattr(wide_h_scratch, "native_module", lambda: native)
    with pytest.raises(Marker) as caught:
        wide_h_scratch.try_wide_prefix(21, 6, 2, 512, 4096, 4096)
    assert caught.value is marker
    assert witness and witness[0]() is not None  # callback frame remains intact
    assert admissions and admissions[0]() is None
    assert ledgers[-1].nodes == 0 and _BUFFERS and not _BUFFERS[-1]


def test_real_cap_error_preserves_exception_and_clears_owned_buffer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _track_buffer(monkeypatch)
    ledger = ResourceLedger(max_nodes=wide_h_scratch.WIDE_SCRATCH_NODES)
    owner = ledger.register("actual-cap-test", "finite_chart_scratch")
    with ledger.reservation(owner, nodes=wide_h_scratch.WIDE_SCRATCH_NODES):
        with pytest.raises(BudgetExhausted, match="state bit budget exceeded"):
            finite_source.admit_finite_radix_source(
                21, 6, 2, 5, 256, scratch_ledger=ledger, scratch_owner=owner
            )
    assert ledger.nodes == 0 and _BUFFERS and not _BUFFERS[-1]
