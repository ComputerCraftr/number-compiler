"""Admission is a checked constant-size source fact, not a target replay."""

from dataclasses import replace

from number_compiler.sequences.double_reverse.c0_growing_source import (
    checked_seed1_growing_anchor,
)
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedDemand,
    growing_edge_source_demand,
)


def test_growing_anchor_is_checked_and_reused() -> None:
    first = checked_seed1_growing_anchor()
    assert first == checked_seed1_growing_anchor()
    assert first is not checked_seed1_growing_anchor()
    assert (first.tick, first.width, first.phase, first.edge) == (16, 8, 0, -4)
    assert first.digits == bytes((1, 7, 7, 8, 1, 5, 6, 8))
    assert first.peak_bits == 25


def test_growing_demand_checks_exact_projection_and_limits() -> None:
    demand = C0PointedDemand(1, 213, 0, 16, 64)
    assert growing_edge_source_demand(demand, 7) == replace(demand, generation=16)
    assert growing_edge_source_demand(replace(demand, generation=225, position=6), 1)
    for bad, count in (
        (replace(demand, seed=2), 1),
        (replace(demand, generation=214), 1),
        (replace(demand, position=6), 2),
        (replace(demand, max_steps=15), 1),
        (replace(demand, max_state_bits=63), 1),
        (demand, 0),
        (demand, True),
    ):
        assert growing_edge_source_demand(bad, count) is None


def test_owner_source_binding_and_continuation_guards() -> None:
    import pytest

    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0PointedOwner,
        GrowingEdgePoint,
    )

    demand = C0PointedDemand(1, 16, 0, 4096, 4096)
    owner = C0PointedOwner(demand, max_nodes=None, max_cache_entries=None)
    first = owner.acquire_rail(213, 10_000, window=(0, 7))
    assert first is not None and first.current == bytes((2, 4, 3, 5, 3, 9, 4))
    receipt = owner.checked_receipt()
    assert type(receipt) is GrowingEdgePoint
    owner.validate_growing_continuation(receipt)
    with pytest.raises(ValueError, match="foreign"):
        owner.validate_growing_continuation(
            replace(receipt, first=replace(receipt.first, edge=-52))
        )
    foreign = C0PointedOwner(demand, max_nodes=None, max_cache_entries=None)
    with pytest.raises(ValueError, match="foreign"):
        foreign.validate_growing_continuation(receipt)
    assert not owner.audit_payloads().invalid
    object.__setattr__(receipt.anchor, "edge", 0)
    with pytest.raises(ValueError, match="altered"):
        owner.validate_growing_continuation(receipt)
    assert checked_seed1_growing_anchor().edge == -4
    assert foreign.acquire_rail(213, 10_000, window=(0, 7)) is not None


def test_failed_continuation_publication_keeps_first_receipt() -> None:
    from unittest.mock import patch

    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0PointedOwner,
    )

    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 4096), max_nodes=None, max_cache_entries=None
    )
    assert owner.acquire_rail(213, 10_000, window=(0, 7)) is not None
    first = owner.checked_receipt()
    reserve = owner.ledger.reserve
    result_owner = owner.audit_payloads().approved[0].owner

    def refuse_result(owner_id: int, entries: int = 0, nodes: int = 0) -> None:
        if owner_id == result_owner:
            raise BlockContextBudgetExceeded("injected publication refusal")
        reserve(owner_id, entries=entries, nodes=nodes)

    with patch.object(owner.ledger, "reserve", side_effect=refuse_result):
        assert owner.acquire_rail(225, 10_000, window=(0, 7)) is not None
    assert owner.checked_receipt() is first
    assert owner.acquire_rail(213, 10_000, window=(0, 7)) is not None
    assert owner.acquire_rail(225, 10_000, window=(0, 7)) is not None


def test_growing_work_limits_and_reuse() -> None:
    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0PointedOwner,
    )

    demand = C0PointedDemand(1, 16, 0, 16, 64)
    owner = C0PointedOwner(demand, max_nodes=10000, max_cache_entries=20000)
    assert owner.acquire_rail(213, 344, window=(0, 7)) is None
    assert owner.checked_receipt() is None
    assert owner.acquire_rail(213, 345, window=(0, 7)) is not None
    first = owner.checked_receipt()
    assert first is not None
    assert owner.acquire_rail(225, 52, window=(0, 7)) is None
    assert owner.checked_receipt() is first
    assert owner.acquire_rail(225, 53, window=(0, 7)) is not None
    assert owner.acquire_rail(225, 1, window=(2, 7)) is not None
    assert owner.ledger.counters["double_reverse_c0_growing_edge_actions"] == 2
    assert not owner.ledger.audit_payload_contracts().invalid


def test_continuation_rejects_in_place_source_and_exit_changes() -> None:
    import pytest

    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0PointedOwner,
        GrowingEdgePoint,
    )

    demand = C0PointedDemand(1, 16, 0, 16, 64)
    for field, value in (
        ("tick", 215),
        ("edge", -52),
        ("states", frozenset((bytes(8),))),
    ):
        owner = C0PointedOwner(demand, max_nodes=10000, max_cache_entries=20000)
        assert owner.acquire_rail(213, 345, window=(0, 7)) is not None
        receipt = owner.checked_receipt()
        assert type(receipt) is GrowingEdgePoint
        object.__setattr__(receipt.first, field, value)
        with pytest.raises(ValueError, match="altered"):
            owner.acquire_rail(225, 53, window=(0, 7))


def test_unfunded_source_is_never_opened() -> None:
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse import c0_growing_source
    from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
        C0PointedOwner,
    )

    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 16, 64), max_nodes=10000, max_cache_entries=20000
    )
    with patch.object(
        c0_growing_source,
        "checked_seed1_growing_anchor",
        side_effect=AssertionError("unfunded source was opened"),
    ):
        for cap in (1, 60, 61):
            assert owner.acquire_rail(213, cap, window=(0, 7)) is None
        assert owner.checked_receipt() is None
