"""Physical endpoints are independent oracles for the two projected rails."""

from dataclasses import replace

import pytest

from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    EVEN_CUT,
    ODD_CUT,
    C0PointedDemand,
    C0PointedOwner,
    PackedC0Point,
)
from number_compiler.sequences.double_reverse.joined_cut_source import (
    joined_band,
    joined_projection,
)
from tests.support.private_attributes import private_test_attribute
from tests.validation.reversal.test_reflected_boundary_closure import literal_snapshots


def test_physical_ports_and_cost_across_distinct_returns() -> None:
    request = C0PointedDemand(1, 9967, 0, 4096, 4096)
    odd, even = (
        C0PointedOwner(
            replace(request, generation=shape.anchor),
            max_nodes=10000,
            max_cache_entries=20000,
        )
        for shape in (ODD_CUT, EVEN_CUT)
    )
    ticks = (9967, 9969, 10543, 11119, 11695, 10437)
    rows = literal_snapshots(1, {v for tick in ticks for v in (tick, tick + 1)})
    for tick in ticks:
        x = odd.acquire_rail(tick, C0_CELL_CAP)
        assert x is not None
        y = even.acquire_rail(tick + 1, C0_CELL_CAP - x.cells)
        assert y is not None
        cut = joined_projection(tick, x, y)
        here = rows[tick]
        g = len(rows[tick + 1]) - len(here)
        low = tuple(map(int, here[::-1][414 - g : 416 - g]))
        high = tuple(map(int, here[413:415]))
        assert (cut.width, cut.growth, cut.low_pair, cut.high_pair) == (
            len(here),
            g,
            low,
            high,
        )
        assert (cut.low_incoming_carry, cut.high_incoming_carry) == (
            int(high[0] >= 5),
            int(low[1] >= 5),
        )
        if tick == 9967:
            assert 0 < x.cells + y.cells < C0_CELL_CAP
        elif tick == 11695:
            assert x.cells == y.cells == 0
        changed = bytearray(y.previous)
        changed[414] = (changed[414] + 5) % 10
        with pytest.raises(ValueError, match="unaligned"):
            joined_projection(tick, x, y._replace(previous=bytes(changed)))
    assert even.acquire_rail(10544, 1) is None
    assert even.acquire_rail(8710, C0_CELL_CAP) is None
    for owner in (odd, even):
        metrics = collect_ledger_metrics(owner.ledger)
        assert (
            metrics.resource_audit_complete and metrics.forbidden_future_payloads == 0
        )
        cached = private_test_attribute(owner, "_checked_cached")
        assert callable(cached)
        receipt = cached()
        assert isinstance(receipt, PackedC0Point)
        assert receipt.returned is not None and receipt.returned.selection is not None
        object.__setattr__(receipt.returned.selection, "offset", 42)
        with pytest.raises(ValueError, match="stale or altered"):
            owner.acquire_rail(owner.demand.generation + 1728, C0_CELL_CAP)


def test_unadmitted_cuts_do_not_acquire_sources() -> None:
    def forbidden(
        _source: C0PointedDemand, _target: int, _cap: int, _window: tuple[int, int]
    ) -> None:
        raise AssertionError("opened an unadmitted source")

    demand = C0PointedDemand(1, 9967, 413, 4096, 4096)
    for outside in (
        replace(demand, generation=9729),
        replace(demand, generation=9968),
        replace(demand, position=4983 - 416),
        replace(demand, position=4982),
        replace(demand, seed=168),
        replace(demand, position=415),
    ):
        assert joined_band(outside, 3, forbidden) is None
