"""Explicit large tiles use exact scalar gates without a full action atlas."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.carry.native_reverse_actions import (
    DiagonalWork,
    diagonal_endpoint,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.native_reverse import (
    NATIVE_ZERO_STRIP_ACTIONS,
)
from tests.sequences.reverse_add.support.reverse_add_source_data import (
    literal_reverse_multiply as literal,
)


@pytest.mark.parametrize("side", (5, 6, 7))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_explicit_geometry_matches_literal_without_atlas(
    side: int, multiplier: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for seed in (0, 1, 1960, 12345678901234567890):
        for steps in (0, 1, 2, 7, 19, 64, 131):
            actual, work = native.multiply(str(seed), multiplier, steps, side)
            assert actual == literal(seed, multiplier, steps)
            assert work[4] == work[5] == 0


@pytest.mark.parametrize("side", (5, 6, 7))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_explicit_geometry_uses_charged_owner_and_rolls_back(
    side: int, multiplier: int
) -> None:
    pytest.importorskip("number_compiler.kernels._reverse_quotients")
    ledger = ResourceLedger()
    owner = ledger.register("large tile scalar test", "scratch")
    steps = 512

    def receive(digits: str, work: DiagonalWork) -> str:
        width = ((196).bit_length() * 30103 + 99999) // 100000
        assert ledger.nodes == ledger.entries == 256 * (width + steps + 256)
        assert work.tiles > 0
        assert work.table_entries == work.table_bytes == 0
        return digits

    try:
        assert diagonal_endpoint(
            ledger, owner, 196, multiplier, steps, 4096, receive, tile_side=side
        ) == literal(196, multiplier, steps)
        assert ledger.nodes == ledger.entries == 0

        def cancel(digits: str, work: DiagonalWork) -> str:
            receive(digits, work)
            raise KeyboardInterrupt

        with pytest.raises(KeyboardInterrupt):
            diagonal_endpoint(
                ledger, owner, 196, multiplier, steps, 4096, cancel, tile_side=side
            )
        assert ledger.nodes == ledger.entries == 0
        assert (
            diagonal_endpoint(
                ledger, owner, 196, multiplier, steps, 16, receive, tile_side=side
            )
            is None
        )
    finally:
        ledger.mark_disposed(owner)


def test_invalid_geometry_is_rejected() -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for side in (2, 8):
        with pytest.raises(ValueError):
            native.multiply("196", 2, 1, side)
    with pytest.raises(ValueError):
        native.multiply("196", 2, 1_000_001, 7)
    ledger = ResourceLedger()
    owner = ledger.register("invalid large tile test", "scratch")
    try:
        for side in (2, 8, True):
            with pytest.raises(ValueError, match="tile side"):
                diagonal_endpoint(
                    ledger, owner, 196, 2, 512, 4096, lambda d, _: d, tile_side=side
                )
    finally:
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("side", (None, 6))
@pytest.mark.parametrize(("multiplier", "steps"), ((2, 4096), (5, 1024)))
def test_strip_reset_only_for_selected_six_side(
    monkeypatch: pytest.MonkeyPatch, multiplier: int, steps: int, side: int | None
) -> None:
    pytest.importorskip("number_compiler.kernels._reverse_quotients")
    seed = 19673482
    expected = literal(seed, multiplier, steps)

    def receive(digits: str, work: DiagonalWork) -> str:
        assert (work.table_bytes == 0) == (side == 6)
        return digits

    for enabled in ("0", "1"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ZERO_STRIP", enabled)
        ledger = ResourceLedger()
        owner = ledger.register("strip geometry test", "scratch")
        try:
            assert (
                diagonal_endpoint(
                    ledger,
                    owner,
                    seed,
                    multiplier,
                    steps,
                    32768,
                    receive,
                    tile_side=side,
                )
                == expected
            )
            counters = ledger.snapshot().counters
            assert (counters.get(NATIVE_ZERO_STRIP_ACTIONS, 0) > 0) == (
                side == 6 and enabled == "1"
            )
        finally:
            ledger.mark_disposed(owner)
