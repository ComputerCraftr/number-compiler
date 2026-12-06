"""The source clock peer holds exactly its admitted lease."""

from threading import Event, Thread

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.comma.source_cycle_store import (
    SourceCycleLease,
    SourceCycleStore,
)


def _ignore(_: int) -> None:
    pass


def test_checked_index_requires_the_live_source_lease() -> None:
    store = SourceCycleStore(ResourceLedger(), shared_cache=False)
    lease = store.load_registered(charge_work=_ignore)
    with lease.checked_index() as source:
        assert source.clock_prefix(0, _ignore, _ignore) == 20
        assert source.artifact_sha256
    forged = SourceCycleLease(store)
    with pytest.raises(PermissionError, match="no longer active"):
        with forged.checked_index():
            pytest.fail("foreign lease admitted the source")
    store.close()
    with pytest.raises(PermissionError, match="no longer active"):
        with lease.checked_index():
            pytest.fail("closed lease admitted the source")


def test_checked_index_releases_the_owner_lock_after_an_exception() -> None:
    store = SourceCycleStore(ResourceLedger(), shared_cache=False)
    lease = store.load_registered(charge_work=_ignore)
    worker: Thread | None = None
    try:
        with pytest.raises(RuntimeError, match="interrupted"):
            with lease.checked_index():
                raise RuntimeError("interrupted")
        finished = Event()

        def close() -> None:
            store.close()
            finished.set()

        worker = Thread(target=close, daemon=True)
        worker.start()
        worker.join(timeout=2)
        assert finished.is_set()
        with pytest.raises(PermissionError, match="no longer active"):
            with lease.checked_index():
                pytest.fail("closed lease admitted the source")
    finally:
        if worker is None or not worker.is_alive():
            store.close()


def test_clock_scratch_is_source_owned_and_rolls_back() -> None:
    ledger = ResourceLedger()
    store = SourceCycleStore(ledger, shared_cache=False)
    lease = store.load_registered(charge_work=_ignore)
    try:
        with lease.checked_index() as source:
            baseline = ledger.nodes
            with pytest.raises(RuntimeError, match="interrupted"):
                with source.clock_scratch() as scratch:
                    scratch.reserve(nodes=3)
                    assert ledger.nodes == baseline + 3
                    raise RuntimeError("interrupted")
            assert ledger.nodes == baseline
        store.close()
        with pytest.raises(PermissionError):
            source.clock_scratch()
    finally:
        store.close()


def test_clock_prefix_program_is_source_owned_and_reused() -> None:
    ledger = ResourceLedger()
    store = SourceCycleStore(ledger, shared_cache=False)
    lease = store.load_registered(charge_work=_ignore)
    try:
        with lease.checked_index() as source:
            program = source.clock_prefix_program(_ignore)
            assert source.clock_prefix_program(_ignore) is program
            assert source.clock_prefix(1939, _ignore, _ignore) == 100003
            assert ledger.counters["comma_index_prefix_decodes"] == 1
        store.close()
        with pytest.raises(PermissionError, match="closed source"):
            source.clock_prefix_program(_ignore)
    finally:
        store.close()
