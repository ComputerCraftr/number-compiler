"""Integrity and exact local carry checks for the packaged staircase table."""

from __future__ import annotations

from io import BytesIO
from pathlib import Path
from unittest.mock import Mock

from pytest import MonkeyPatch

from number_compiler.arithmetic.automata import staircase_ring as ring


def test_cyclic_single_tick_inverse_for_both_phases() -> None:
    words = (bytes(range(10)), bytes((4, 8, 2, 7, 5, 0, 0, 9, 1, 3)))
    for tick in (0, 1):
        for word in words:
            assert (
                ring.cyclic_single_tick(
                    ring.cyclic_single_tick(word, tick, inverse=False),
                    tick,
                    inverse=True,
                )
                == word
            )


def test_tampered_checkpoint_refuses_and_signed_route_remains_available(
    monkeypatch: MonkeyPatch, tmp_path: Path
) -> None:
    data = ring.checkpoint_data()
    assert data is not None
    altered = bytearray(data)
    altered[100] ^= 1
    (tmp_path / "kernels").mkdir()
    (tmp_path / "kernels" / "staircase_ring_checkpoints_v1.bin").write_bytes(altered)
    monkeypatch.setattr(ring, "files", Mock(return_value=tmp_path))
    ring.checkpoint_data.cache_clear()
    try:
        assert ring.checkpoint_terminal(66) is None
        assert ring.bounded_ring_terminal(33) is None
        assert ring.bounded_ring_terminal(1) is not None
    finally:
        ring.checkpoint_data.cache_clear()


def test_oversized_checkpoint_read_is_bounded(monkeypatch: MonkeyPatch) -> None:
    requests: list[int | None] = []

    class TrackedStream(BytesIO):
        def read(self, size: int | None = -1) -> bytes:
            requests.append(size)
            return super().read() if size is None else super().read(size)

    class OversizedResource:
        def joinpath(self, *_parts: str) -> OversizedResource:
            return self

        def open(self, mode: str) -> TrackedStream:
            assert mode == "rb"
            return TrackedStream(b"0" * (ring.CHECKPOINT_BYTES + 100))

    monkeypatch.setattr(ring, "files", Mock(return_value=OversizedResource()))
    ring.checkpoint_data.cache_clear()
    try:
        assert ring.checkpoint_data() is None
        assert requests == [ring.CHECKPOINT_BYTES + 1]
        assert ring.bounded_ring_terminal(33) is None
        assert ring.bounded_ring_terminal(1) is not None
    finally:
        ring.checkpoint_data.cache_clear()
