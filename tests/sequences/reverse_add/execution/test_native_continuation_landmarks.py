"""Native continuation checkpoints retain source and transaction authority."""

from __future__ import annotations

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from threading import Event
from typing import cast

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import OwnedMemo
from number_compiler.resources.process_cache import (
    CacheRecord,
    FullKey,
    ProcessCache,
    temporary_process_cache,
)
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_carry_window as window,
)
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
)


def test_landmarks_publish_only_after_receipt(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = PackedQ19.from_digits((6, 9, 1))
    expected = {n: source.advance_repeated(n) for n in (64, 96)}
    ledger = ResourceLedger()
    owner = ledger.register("native checkpoint test", "scratch")
    calls: list[int] = []
    fallback: list[int] = []

    def account(_count: int, _rounds: int) -> None:
        fallback.append(1)

    def native(
        frame: PackedQ19,
        steps: int,
        _ledger: ResourceLedger | None,
        _owner: int | None,
    ) -> PackedQ19 | None:
        calls.append(steps)
        return None

    monkeypatch.setattr(window, "_native_segment", native)
    try:
        with temporary_process_cache(ProcessCache()):
            with pytest.raises(RuntimeError, match="receiver"):
                with window.completed_continuation(
                    source,
                    96,
                    shared_cache=True,
                    before_step=account,
                    ledger=ledger,
                    scratch_owner=owner,
                ):
                    raise RuntimeError("receiver failed")
            assert ledger.account_usage(owner) == (0, 0)
            with window.completed_continuation(
                source,
                96,
                shared_cache=True,
                before_step=account,
                ledger=ledger,
                scratch_owner=owner,
            ) as (target, reused):
                assert reused == 0
                assert target == expected[96]
            assert fallback
            previous = tuple(calls)
            previous_fallback = len(fallback)
            with window.completed_continuation(
                source,
                64,
                shared_cache=True,
                before_step=account,
                ledger=ledger,
                scratch_owner=owner,
            ) as (target, reused):
                assert reused == 64
                assert target == expected[64]
            assert tuple(calls) == previous
            assert len(fallback) == previous_fallback
            foreign = PackedQ19.from_digits((7, 9, 1))
            with window.completed_continuation(
                foreign,
                64,
                shared_cache=True,
                before_step=account,
                ledger=ledger,
                scratch_owner=owner,
            ) as (target, reused):
                assert reused == 0
                assert target == foreign.advance_repeated(64)
    finally:
        assert ledger.account_usage(owner) == (0, 0)
        ledger.mark_disposed(owner)


def test_native_segment_keeps_h12_physical_landmarks(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = PackedQ19.from_digits((6, 9, 1))
    ledger = ResourceLedger()
    owner = ledger.register("native physical landmarks", "scratch")
    segments: list[int] = []

    def native(
        frame: PackedQ19, steps: int, _ledger: ResourceLedger | None, _owner: int | None
    ) -> PackedQ19 | None:
        if steps < 64:
            return None
        segments.append(steps)
        return frame.advance_repeated(steps)

    def run(steps: int) -> tuple[PackedQ19, int]:
        with window.completed_continuation(
            source,
            steps,
            carry_window=True,
            shared_cache=True,
            before_step=lambda _cells, _rounds: None,
            ledger=ledger,
            scratch_owner=owner,
        ) as receipt:
            return receipt

    monkeypatch.setattr(window, "_native_segment", native)
    try:
        with temporary_process_cache(ProcessCache()):
            assert run(512) == (source.advance_repeated(512), 0)
            assert segments
            before = tuple(segments)
            for steps in (256, 128):
                assert run(steps) == (source.advance_repeated(steps), steps)
            assert tuple(segments) == before
            assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("guarded", [False, True])
@pytest.mark.parametrize("fail_late", [False, True])
def test_failed_landmark_publication_leaves_no_partial_receipt(
    monkeypatch: pytest.MonkeyPatch, guarded: bool, fail_late: bool
) -> None:
    source = PackedQ19.from_digits((6, 9, 1))
    ledger = ResourceLedger()
    owner = ledger.register("failed checkpoint publication", "scratch")
    cache = ProcessCache()
    entry_store: object = object.__getattribute__(cache, "_entries")
    original_write = cast(
        Callable[[OwnedMemo[FullKey, CacheRecord], FullKey, CacheRecord], None],
        object.__getattribute__(OwnedMemo, "__setitem__"),
    )
    attempts = 0
    fail_on = 2

    def fail_write(
        store: OwnedMemo[FullKey, CacheRecord], key: FullKey, value: CacheRecord
    ) -> None:
        nonlocal attempts
        original_write(store, key, value)
        if store is entry_store:
            attempts += 1
            if (not fail_late and attempts == fail_on) or (
                fail_late
                and key[1][:-1] == (image.pairs, image.count, image.center)
                and key[1][-1] == -1
            ):
                raise RuntimeError("checkpoint publication failed after write")

    image = window.physical_carry_image(source) if guarded else source
    try:
        with temporary_process_cache(cache):
            with cache.acquire("control", "test", (1,)) as unrelated:
                assert unrelated.put((1,), (2,))
            before = cache.stats()
            with monkeypatch.context() as patch:
                patch.setattr(OwnedMemo, "__setitem__", fail_write)
                with pytest.raises(RuntimeError, match="checkpoint publication failed"):
                    with window.completed_continuation(
                        source,
                        108 if guarded else 96,
                        carry_window=guarded,
                        shared_cache=True,
                        before_step=lambda _cells, _rounds: None,
                        ledger=ledger,
                        scratch_owner=owner,
                    ):
                        pass
            assert attempts >= 2
            after = cache.stats()
            assert (after.entries, after.bytes, after.puts) == (
                before.entries,
                before.bytes,
                before.puts,
            )
            assert after.active_leases == 0
            assert ledger.account_usage(owner) == (0, 0)
            with cache.acquire("control", "test", (1,)) as unrelated:
                assert unrelated.get((1,)) == (2,)
            with window.completed_continuation(
                source,
                64,
                carry_window=guarded,
                shared_cache=True,
                before_step=lambda _cells, _rounds: None,
                ledger=ledger,
                scratch_owner=owner,
            ) as (target, reused):
                assert reused == 0
                assert target == source.advance_repeated(64)
    finally:
        assert ledger.account_usage(owner) == (0, 0)
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("stale", [False, True])
def test_checkpoint_batch_refusal_keeps_no_reusable_prefix(stale: bool) -> None:
    source = PackedQ19.from_digits((6, 9, 1))
    cache = ProcessCache(max_entries=5)
    ledger = ResourceLedger()
    owner = ledger.register("checkpoint batch refusal", "scratch")
    try:
        with temporary_process_cache(cache):
            pending = window.completed_continuation(
                source,
                96,
                shared_cache=True,
                before_step=lambda _cells, _rounds: None,
                ledger=ledger,
                scratch_owner=owner,
            )
            if stale:
                with pytest.raises(RuntimeError, match="stale"):
                    with pending:
                        cache.reset()
            else:
                with pending:
                    pass
            assert cache.stats().entries == 0
            assert cache.stats().active_leases == 0
            assert ledger.account_usage(owner) == (0, 0)
            with window.completed_continuation(
                source,
                64,
                shared_cache=True,
                before_step=lambda _cells, _rounds: None,
            ) as (result, reused):
                assert reused == 0
                assert result == source.advance_repeated(64)
    finally:
        ledger.mark_disposed(owner)


def test_concurrent_shorter_receipt_keeps_longer_frontier() -> None:
    source = PackedQ19.from_digits((6, 9, 1))
    shorter_ready = Event()
    longer_done = Event()

    def run_shorter() -> None:
        with window.completed_continuation(
            source,
            96,
            shared_cache=True,
            before_step=lambda _cells, _rounds: None,
        ):
            shorter_ready.set()
            assert longer_done.wait(5)

    with temporary_process_cache(ProcessCache()), ThreadPoolExecutor(1) as executor:
        pending = executor.submit(run_shorter)
        try:
            assert shorter_ready.wait(5)
            with window.completed_continuation(
                source,
                128,
                shared_cache=True,
                before_step=lambda _cells, _rounds: None,
            ):
                pass
        finally:
            longer_done.set()
        pending.result(timeout=5)
        with window.completed_continuation(
            source,
            140,
            shared_cache=True,
            before_step=lambda _cells, _rounds: None,
        ) as (target, reused):
            assert reused == 128
            assert target == source.advance_repeated(140)
