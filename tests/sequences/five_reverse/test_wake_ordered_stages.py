"""Ordered wake ports follow the issued finite physical clearance."""

from __future__ import annotations

import pytest

from number_compiler.resources.metric_keys import arithmetic_automata as keys
from number_compiler.sequences.five_reverse.padded_edge import five_padded_origin
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _seed(clearance: int = 201) -> int:
    low = "512966670" + "3" * clearance + "4" + "137" * 45 + "7"
    return int(low[::-1])


def _advance(value: int, ticks: int) -> int:
    for _ in range(ticks):
        value = 5 * int(str(value)[::-1])
    return value


@pytest.mark.parametrize("ticks", (16, 18, 20, 22, 24, 26, 96))
def test_ordered_wake_readout_uses_actual_prior_ports(
    ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _seed()
    prior = tuple(int(x) for x in str(_advance(seed, ticks - 2))[::-1])
    final = tuple(int(x) for x in str(_advance(seed, ticks))[::-1])
    pairs = ticks // 2
    crop = five_padded_origin(pairs) - five_padded_origin(pairs - 1)
    monkeypatch.setattr(
        FiveReverseTerm,
        "_endpoint_value",
        lambda *_args: pytest.fail("unexpected endpoint"),
    )
    with FiveReverseTerm(seed, ticks, max_steps=ticks, max_state_bits=8192) as term:
        for start in (0, 5, 20):
            band = term.read_ordered_train_band(start, 6)
            assert band is not None
            assert band.source.seed == seed and band.pairs == pairs
            assert band.origin == five_padded_origin(pairs)
            assert band.raw_start == start + band.origin
            assert (
                tuple(stage.digit for stage in band.stages) == final[start : start + 6]
            )
            for offset, stage in enumerate(band.stages):
                raw = start + crop + offset

                def at(index: int) -> int:
                    return 0 if index < 0 else prior[index]

                assert (stage.left.left, stage.left.right, stage.right.right) == (
                    at(raw - 2),
                    at(raw - 1),
                    at(raw),
                )
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS]
            == 18
        )
        assert not term.has_cached_endpoint()


def test_wake_ordered_readout_refuses_unsupported_source_and_budget() -> None:
    with FiveReverseTerm(_seed(15), 16, max_steps=16, max_state_bits=8192) as term:
        assert term.read_ordered_train_band(0, 3) is None
    with FiveReverseTerm(
        _seed(), 16, max_steps=16, max_state_bits=8192, max_context_nodes=1
    ) as term:
        assert term.read_ordered_train_band(0, 3) is None
    with FiveReverseTerm(_seed(), 17, max_steps=17, max_state_bits=8192) as term:
        assert term.read_ordered_train_band(0, 3) is None


def test_long_demand_uses_exact_remaining_clearance_without_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse.padded_edge import (
        FIVE_PADDED_EDGE_PHASES,
        FIVE_PADDED_WAKE,
    )
    from number_compiler.sequences.five_reverse.padded_train import (
        wake_remaining_clearance,
    )

    ticks = 400
    pairs = ticks // 2
    seed = _seed(401)
    final = tuple(int(x) for x in str(_advance(seed, ticks))[::-1])
    cycles, phase = divmod(pairs, len(FIVE_PADDED_EDGE_PHASES))
    limit = (
        len(FIVE_PADDED_EDGE_PHASES[phase])
        + cycles * len(FIVE_PADDED_WAKE)
        + wake_remaining_clearance(401, pairs)
    )
    monkeypatch.setattr(
        FiveReverseTerm,
        "_endpoint_value",
        lambda *_args: pytest.fail("unexpected endpoint"),
    )
    with FiveReverseTerm(seed, ticks, max_steps=ticks, max_state_bits=8192) as term:
        band = term.read_ordered_train_band(limit - 1, 1)
        assert band is not None
        assert band.stages[0].digit == final[limit - 1]
        assert term.read_ordered_train_band(limit, 1) is None
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS] == 1
        )
        assert not term.has_cached_endpoint()
    with FiveReverseTerm(
        _seed(399), ticks, max_steps=ticks, max_state_bits=8192
    ) as term:
        assert term.read_ordered_train_band(0, 1) is None


def test_wake_ordered_seam_tamper_releases_reservation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse import padded_train
    from number_compiler.sequences.five_reverse.padded_edge import (
        FivePairedStage,
        FiveStagePort,
        join_five_stage_ports,
    )

    def changed(left: FiveStagePort, right: FiveStagePort) -> FivePairedStage:
        return join_five_stage_ports(left, right._replace(left=(right.left + 2) % 10))

    with FiveReverseTerm(_seed(), 24, max_steps=24, max_state_bits=8192) as term:
        assert term.read_ordered_train_band(20, 1) is not None
        before = (term.resource_ledger.nodes, term.resource_ledger.entries)
        prior = term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS]
        monkeypatch.setattr(padded_train, "join_five_stage_ports", changed)
        with pytest.raises(ValueError, match="seam"):
            term.read_ordered_train_band(20, 3)
        assert (term.resource_ledger.nodes, term.resource_ledger.entries) == before
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS]
            == prior
        )
        assert not term.has_cached_endpoint()


def test_even_clearance_keeps_the_proved_odd_subrun() -> None:
    ticks = 96
    seed = _seed(202)
    final = tuple(int(x) for x in str(_advance(seed, ticks))[::-1])
    with FiveReverseTerm(seed, ticks, max_steps=ticks, max_state_bits=8192) as term:
        band = term.read_ordered_train_band(20, 6)
        assert band is not None
        assert tuple(stage.digit for stage in band.stages) == final[20:26]
        assert not term.has_cached_endpoint()


@pytest.mark.parametrize("ticks,clearance", ((96, 201), (400, 401)))
def test_hermite_demand_consumes_ordered_wake_without_endpoint(
    ticks: int, clearance: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _seed(clearance)
    digits = tuple(int(x) for x in str(_advance(seed, ticks))[::-1][20:26])
    expected = (
        sum((-1) ** i * digit for i, digit in enumerate(digits)) % 16,
        sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(digits) if i) % 16,
    )
    monkeypatch.setattr(
        FiveReverseTerm,
        "_endpoint_value",
        lambda *_args: pytest.fail("unexpected endpoint"),
    )
    monkeypatch.setattr(
        FiveReverseTerm, "_next", lambda *_args: pytest.fail("unexpected replay")
    )
    with FiveReverseTerm(seed, ticks, max_steps=ticks, max_state_bits=8192) as term:
        assert term.read_spatial_hermite(20, 6) == expected
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS] == 6
        )
        assert term.resource_ledger.counters[keys.REFLECTED_STRIP_WAKE_BAND_HITS] == 1
        assert not term.has_cached_endpoint()


def test_hermite_wake_refuses_exhausted_clearance_without_endpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        FiveReverseTerm,
        "_endpoint_value",
        lambda *_args: pytest.fail("unexpected endpoint"),
    )
    with FiveReverseTerm(_seed(95), 96, max_steps=96, max_state_bits=8192) as term:
        assert term.read_spatial_hermite(20, 6) is None
        assert not term.resource_ledger.counters.get(
            keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS
        )
        assert not term.has_cached_endpoint()


def test_hermite_rejects_changed_ordered_crop(monkeypatch: pytest.MonkeyPatch) -> None:
    from dataclasses import replace

    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.five_reverse.padded_train import (
        FiveOrderedStageBand,
        FivePaddedWake,
    )

    original = FivePaddedWake.read_stages

    def changed(
        self: FivePaddedWake,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> FiveOrderedStageBand | None:
        band = original(self, start, count, pairs, ledger, scratch_owner)
        assert band is not None
        return replace(band, origin=band.origin + 1)

    monkeypatch.setattr(FivePaddedWake, "read_stages", changed)
    with FiveReverseTerm(_seed(), 96, max_steps=96, max_state_bits=8192) as term:
        with pytest.raises(ValueError, match="source or crop changed"):
            term.read_spatial_hermite(20, 6)
        assert not term.has_cached_endpoint()
