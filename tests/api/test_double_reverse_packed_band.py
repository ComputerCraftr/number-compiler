"""Source-bound low-band reuse through the public 2rev10 CLI."""

from __future__ import annotations

import json
from dataclasses import replace
from typing import TYPE_CHECKING

import pytest

from number_compiler.api import cli, number_api
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse import (
    c0_pointed_aperture,
    packed_c0_aperture,
    reflected_boundary_return,
    suffix_return_miter,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from tests.support.private_attributes import private_test_attribute
from tests.validation.reversal.test_reflected_boundary_closure import literal_snapshots

if TYPE_CHECKING:
    from collections.abc import Callable


def _arguments(tick: int) -> list[str]:
    return [
        "2rev10",
        "--seed",
        "1",
        "--nth",
        str(tick),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--spatial-band-start",
        "413",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
    ]


def _forbidden(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("packed low band opened another execution path")


def test_packed_band_uses_one_source_receipt_for_distinct_ticks(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    ticks = (9967, 10543, 11119, 11695)
    rows = literal_snapshots(1, set(ticks))
    compiler = number_api.NumberCompiler(
        max_context_nodes=10000, max_cache_entries=20000
    )

    def shared_compiler(**_kwargs: object) -> number_api.NumberCompiler:
        return compiler

    monkeypatch.setattr(number_api, "NumberCompiler", shared_compiler)
    owners: list[c0_pointed_aperture.C0PointedOwner] = []
    original: Callable[..., object] = c0_pointed_aperture.C0PointedOwner.acquire_packed

    def capture(
        owner: c0_pointed_aperture.C0PointedOwner,
        demand: c0_pointed_aperture.C0PointedDemand,
    ) -> object:
        owners.append(owner)
        return original(owner, demand)

    monkeypatch.setattr(c0_pointed_aperture.C0PointedOwner, "acquire_packed", capture)
    monkeypatch.setattr(DoubleReverseTerm, "__init__", _forbidden)
    for name in ("_portable", "_native", "_native_rail"):
        monkeypatch.setattr(c0_pointed_aperture, name, _forbidden)
    monkeypatch.setattr(reflected_boundary_return, "prepare_joined_cut_415", _forbidden)
    monkeypatch.setattr(
        reflected_boundary_return, "close_reflected_boundary", _forbidden
    )

    for index, tick in enumerate(ticks):
        if index:
            monkeypatch.setattr(
                packed_c0_aperture, "issue_packed_c0_aperture", _forbidden
            )
            monkeypatch.setattr(suffix_return_miter, "check_suffix_return", _forbidden)
        assert cli.main(_arguments(tick)) == 0
        packet = json.loads(capsys.readouterr().out)
        digits = packet["info"]["spatial.digit-band"]["digits"]
        assert packet["value"] is None
        assert digits == rows[tick][-416:-413][::-1] == "867"

    assert len(owners) == 4 and all(owner is owners[0] for owner in owners)
    owner = owners[0]
    counters = owner.ledger.counters
    assert counters[keys.DOUBLE_REVERSE_C0_POINT_ACQUISITIONS] == 1
    assert counters[keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS] == 3
    assert counters[keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_HITS] == 3
    assert counters[keys.DOUBLE_REVERSE_C0_SUFFIX_TRANSPORTED_TICKS] == 576 * 6

    demand = replace(owner.demand, position=413)
    before = owner.ledger.snapshot()
    for rejected, count in (
        (replace(demand, seed=168), 3),
        (replace(demand, position=415), 3),
        (replace(demand, generation=9969), 3),
        (replace(demand, generation=9729), 3),
        (replace(demand, generation=11457), 3),
        (replace(demand, max_steps=1788), 3),
        (demand, 0),
    ):
        assert owner.acquire_packed_band(rejected, count) is None
    assert owner.ledger.snapshot() == before

    checked = private_test_attribute(owner, "_checked_cached")
    assert callable(checked)
    aperture = private_test_attribute(checked(), "aperture")
    assert isinstance(aperture, packed_c0_aperture.PackedC0Aperture)
    object.__setattr__(aperture, "phase", 1)
    try:
        with pytest.raises(ValueError, match="stale or altered"):
            owner.acquire_packed_band(replace(demand, generation=11695), 3)
    finally:
        object.__setattr__(aperture, "phase", 3)


def test_early_odd_band_uses_its_own_alignment_and_projection() -> None:
    demand = c0_pointed_aperture.C0PointedDemand(1, 4351, 111, 4096, 4096)
    anchor = c0_pointed_aperture.packed_c0_source_demand(demand)
    assert anchor is not None
    assert anchor == replace(demand, generation=2623, position=0)
    owner = c0_pointed_aperture.C0PointedOwner(
        anchor, max_nodes=10000, max_cache_entries=20000
    )
    assert owner.acquire_packed_band(demand, 4) is None
    assert not owner.has_result
    reference = literal_snapshots(1, {4351, 4927})
    for tick, row in reference.items():
        point = replace(demand, generation=tick)
        assert owner.acquire_packed_band(point, 3) == tuple(
            map(int, row[-114:-111][::-1])
        )
    assert (
        owner.ledger.counters[keys.DOUBLE_REVERSE_C0_PACKED_CELL_EVALUATIONS] == 298226
    )
    assert owner.acquire_packed_band(replace(demand, generation=9967), 3) is None
    assert owner.acquire_packed_band(replace(demand, generation=4353), 3) is None
    assert owner.acquire_packed_band(replace(demand, max_state_bits=1327), 3) is None
