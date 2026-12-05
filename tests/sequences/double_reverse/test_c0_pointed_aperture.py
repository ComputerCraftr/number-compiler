"""The residue-class chooser agrees with the literal geometry search."""

from itertools import product
from typing import cast

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedAperture,
    C0PointedDemand,
    C0PointedOwner,
    c0_pointed_aperture,
    select_c0_aperture,
)


def test_exact_fifth_digit_selects_an_unequal_receiving_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_digits: tuple[int, int, int, int]) -> tuple[int, int]:
        raise AssertionError("five-cell selection repeated the four-cell guard")

    with monkeypatch.context() as scoped:
        scoped.setattr(
            "number_compiler.sequences.double_reverse.c0_pointed_aperture.four_tick_source_responses",
            forbidden,
        )
        exact = c0_pointed_aperture(
            1,
            30,
            3,
            max_steps=200,
            max_state_bits=1024,
            ledger=ResourceLedger(),
            retain_source=True,
        )
    assert exact is not None and exact.digit == 2
    assert tuple(exact.source_low[:5]) == (2, 4, 3, 3, 3)
    assert (
        c0_pointed_aperture(
            1,
            30,
            3,
            max_steps=200,
            max_state_bits=1024,
            ledger=ResourceLedger(),
        )
        is None
    )
    value = 1
    for _ in range(30):
        value = 2 * int(str(value)[::-1])
    assert value // 1000 % 10 == exact.digit


@pytest.mark.parametrize("mantissa", (1, 168))
def test_large_zero_suffix_uses_the_physical_first_step_without_widening_caps(
    mantissa: int,
) -> None:
    seed = mantissa * 10**1300
    ledger = ResourceLedger()
    result = c0_pointed_aperture(
        seed,
        30,
        3,
        max_steps=200,
        max_state_bits=16384,
        ledger=ledger,
        retain_source=True,
    )
    control = c0_pointed_aperture(
        mantissa,
        30,
        3,
        max_steps=200,
        max_state_bits=16384,
        ledger=ResourceLedger(),
        retain_source=True,
    )
    assert result is not None and control is not None
    assert (result.digit, result.width, result.source_low) == (
        control.digit,
        control.width,
        control.source_low,
    )
    assert result.literal_cells == control.literal_cells + 1300
    assert ledger.counters["double_reverse_c0_zero_source_digits"] == 1300 + len(
        str(mantissa)
    )
    assert ledger.entries == ledger.nodes == 0
    assert (
        c0_pointed_aperture(
            seed,
            30,
            3,
            max_steps=200,
            max_state_bits=16384,
            ledger=ResourceLedger(),
            retain_source=False,
        )
        is None
    )

    source_guard = ResourceLedger()
    assert (
        c0_pointed_aperture(
            seed + 1,
            30,
            3,
            max_steps=200,
            max_state_bits=16384,
            ledger=source_guard,
            retain_source=True,
        )
        is None
    )
    assert source_guard.counters["double_reverse_c0_source_guard_refusals"] == 1
    packed_bound = 8 * ((seed.bit_length() + 2) // 3)
    assert (
        c0_pointed_aperture(
            seed,
            30,
            3,
            max_steps=200,
            max_state_bits=packed_bound,
            ledger=ResourceLedger(),
            retain_source=True,
        )
        is not None
    )
    for rejected, cap, counter in (
        (seed, seed.bit_length() - 1, "double_reverse_c0_source_budget_refusals"),
        (seed, packed_bound - 1, "double_reverse_c0_source_bound_refusals"),
        (seed + 1, packed_bound - 1, "double_reverse_c0_source_bound_refusals"),
    ):
        limited = ResourceLedger()
        assert (
            c0_pointed_aperture(
                rejected,
                30,
                3,
                max_steps=200,
                max_state_bits=cap,
                ledger=limited,
                retain_source=True,
            )
            is None
        )
        assert limited.counters[counter] == 1
        assert limited.entries == limited.nodes == 0
    limited = ResourceLedger()
    assert (
        c0_pointed_aperture(
            (10**1233 + 1) * 10**68,
            30,
            3,
            max_steps=200,
            max_state_bits=16384,
            ledger=limited,
            retain_source=True,
        )
        is None
    )
    assert limited.counters["double_reverse_c0_inner_limit_refusals"] == 1
    assert limited.entries == limited.nodes == 0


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


def test_source_views_are_bound_to_one_issued_width_and_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand(1, 8, 4, 32, 1024)
    point = C0PointedAperture(
        5, 22, 1, 1, 1, 2, 3, 4, False, 20, 4, bytes((5, 0, 8, 5, 2, 7))
    )
    owner = C0PointedOwner(demand, max_nodes=None, max_cache_entries=1)
    calls = 0

    def acquire(*args: object, **kwargs: object) -> C0PointedAperture:
        nonlocal calls
        calls += 1
        return point

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        acquire,
    )
    views = owner.paired_source_views(demand, 20)
    assert views is not None
    suffix, reverse_prefix, fifth, carry = views
    assert bytes(suffix) == bytes((7, 2, 5, 8, 0, 5))
    assert bytes(reverse_prefix) == bytes((5, 0, 8, 5, 2, 7))
    assert suffix.obj is reverse_prefix.obj is point.source_low
    assert fifth == 7
    assert carry == 1
    assert owner.paired_source_views(demand, 20) is not None and calls == 1
    advanced = owner.advance_source_pair(demand, 20)
    assert advanced is not None
    _, next_low = advanced
    full = 12_345_678_901_234_725_805
    for _ in range(2):
        full = 2 * int(str(full)[::-1])
    assert next_low == bytes(map(int, str(full)[::-1][: len(next_low)]))
    cells = owner.ledger.counters["double_reverse_c0_rail_pair_cells"]
    assert cells == 2 * len(next_low)
    assert owner.advance_source_pair(demand, 20) == advanced
    assert owner.ledger.counters["double_reverse_c0_rail_pair_cells"] == cells
    assert owner.ledger.counters["double_reverse_c0_rail_pair_hits"] == 1
    assert calls == 1
    point = next(
        value
        for _, value in owner.ledger.iter_payloads()
        if isinstance(value, C0PointedAperture)
    )
    audit = collect_ledger_metrics(owner.ledger, audit_payloads=True)
    assert audit.resource_audit_complete == 1 and audit.forbidden_future_payloads == 0
    original = point.source_low
    object.__setattr__(point, "source_low", bytes((5, 0, 8, 5, 2, 8)))
    try:
        altered_audit = collect_ledger_metrics(owner.ledger, audit_payloads=True)
        assert altered_audit.forbidden_future_payloads is not None
        assert altered_audit.forbidden_future_payloads > 0
        with pytest.raises(ValueError, match="stale or altered"):
            owner.paired_source_views(demand, 20)
    finally:
        object.__setattr__(point, "source_low", original)
    with pytest.raises(ValueError, match="physical guard"):
        owner.paired_source_views(demand, 21)
    with pytest.raises(ValueError, match="source and guards"):
        owner.paired_source_views(C0PointedDemand(2, 8, 4, 32, 1024), 20)

    untouched = C0PointedOwner(demand, max_nodes=None, max_cache_entries=1)
    with pytest.raises(ValueError, match="physical guard"):
        untouched.paired_source_views(demand, 21)
    assert untouched.ledger.entries == untouched.ledger.nodes == 0
    with pytest.raises(ValueError, match="physical guard"):
        untouched.paired_source_views(demand, cast(int, 20.0))
    assert calls == 2


def test_source_pair_quiet_step_loses_one_halo_cell(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    demand = C0PointedDemand(1, 8, 4, 32, 1024)
    point = C0PointedAperture(
        5, 22, 1, 1, 1, 2, 3, 4, False, 20, 4, bytes((4, 0, 8, 5, 2, 7))
    )

    def acquire(*args: object, **kwargs: object) -> C0PointedAperture:
        return point

    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.c0_pointed_aperture.c0_pointed_aperture",
        acquire,
    )
    owner = C0PointedOwner(demand, max_nodes=None, max_cache_entries=1)
    result = owner.advance_source_pair(demand, 20)
    assert result is not None
    _, next_low = result
    full = 12_345_678_901_234_725_804
    for _ in range(2):
        full = 2 * int(str(full)[::-1])
    assert len(next_low) == len(point.source_low) - 1
    assert next_low == bytes(map(int, str(full)[::-1][: len(next_low)]))
