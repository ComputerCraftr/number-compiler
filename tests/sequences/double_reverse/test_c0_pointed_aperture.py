"""The residue-class chooser agrees with the literal geometry search."""

from itertools import product

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedAperture,
    C0PointedDemand,
    C0PointedOwner,
    select_c0_aperture,
)


def test_first_viable_aperture_by_all_width_residues() -> None:
    for phase, ticks, stop in product(range(4), range(37), range(4, 27)):
        widths = [5]
        for t in range(ticks):
            widths.append(widths[-1] + ((phase + t) % 4 in (0, 3)))
        expected = None
        for anchor in range(ticks % 2, ticks + 1, 2):
            pairs = (ticks - anchor) // 2
            halo = stop + sum(
                (phase + anchor + 2 * i) % 4 in (1, 2) for i in range(pairs)
            )
            if halo <= widths[anchor]:
                expected = anchor, widths[anchor], halo
                break
        plan = select_c0_aperture(5, phase, ticks, stop)
        assert (
            None if plan is None else (plan.offset, plan.width, plan.halo)
        ) == expected


def test_owner_publishes_only_success_and_rechecks_receiving_guards(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand(1, 9967, 414, 4096, 16384)
    owner = C0PointedOwner(demand, max_nodes=None, max_cache_entries=1)
    calls = 0
    point = C0PointedAperture(6, 100, 1, 1, 1, 2, 3, 4, False)

    def acquire(*args: object, **kwargs: object) -> C0PointedAperture | None:
        nonlocal calls
        calls += 1
        return None if calls == 1 else point

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        acquire,
    )
    assert owner.acquire(demand) is None
    assert owner.acquire(demand) is point
    assert owner.acquire(demand) is point
    assert calls == 2
    assert owner.ledger.counters == {
        "double_reverse_c0_point_acquisitions": 2,
        "double_reverse_c0_point_publications": 1,
        "double_reverse_c0_point_cache_hits": 1,
    }
    for other in (
        C0PointedDemand(2, 9967, 414, 4096, 16384),
        C0PointedDemand(1, 9969, 414, 4096, 16384),
        C0PointedDemand(1, 9967, 415, 4096, 16384),
        C0PointedDemand(1, 9967, 414, 3874, 16384),
        C0PointedDemand(1, 9967, 414, 4096, 15495),
    ):
        with pytest.raises(ValueError, match="source and guards"):
            owner.acquire(other)
    assert calls == 2
    owner.ledger.max_nodes = 0
    with pytest.raises(BlockContextBudgetExceeded, match="current budget"):
        owner.acquire(demand)
    assert calls == 2


def test_cache_capacity_refusal_never_retains_a_point(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand(1, 9967, 414, 4096, 16384)
    owner = C0PointedOwner(demand, max_nodes=None, max_cache_entries=0)
    calls = 0
    point = C0PointedAperture(6, 100, 1, 1, 1, 2, 3, 4, False)

    def acquire(*args: object, **kwargs: object) -> C0PointedAperture:
        nonlocal calls
        calls += 1
        return point

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        acquire,
    )
    assert owner.acquire(demand) is point
    assert owner.acquire(demand) is point
    assert calls == 2 and owner.ledger.entries == 0
    assert "double_reverse_c0_point_publications" not in owner.ledger.counters


def test_large_source_receipt_charges_its_integer_limbs(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand((1 << 4095) + 1, 9967, 414, 4096, 16384)
    point = C0PointedAperture(6, 5000, 1, 1, 3875, 3044, 1, 1, False)

    def acquire(*args: object, **kwargs: object) -> C0PointedAperture:
        return point

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        acquire,
    )
    # Sixty-four source limbs and four single-limb guards accompany the point.
    required = 16 + 64 + 4
    tight = C0PointedOwner(demand, max_nodes=required - 1, max_cache_entries=1)
    assert tight.acquire(demand) is point
    assert tight.ledger.nodes == tight.ledger.entries == 0
    assert not tight.has_result
    exact = C0PointedOwner(demand, max_nodes=required, max_cache_entries=1)
    assert exact.acquire(demand) is point
    assert exact.ledger.nodes == required and exact.ledger.entries == 1
    assert exact.acquire(demand) is point


def test_acquisition_failure_does_not_publish(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand(1, 9967, 414, 4096, 16384)
    owner = C0PointedOwner(demand, max_nodes=1, max_cache_entries=1)

    def refuse(*args: object, **kwargs: object) -> None:
        raise BlockContextBudgetExceeded("no room")

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        refuse,
    )
    with pytest.raises(BlockContextBudgetExceeded):
        owner.acquire(demand)
    assert owner.ledger.entries == owner.ledger.nodes == 0
    assert "double_reverse_c0_point_publications" not in owner.ledger.counters
