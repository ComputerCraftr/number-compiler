"""Join two independently closed C0 projections at the original physical clock."""

from __future__ import annotations

from dataclasses import fields, replace
from typing import TYPE_CHECKING, NamedTuple

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import double_reverse as keys

from .c0_pointed_aperture import (
    C0_CELL_CAP,
    EVEN_CUT,
    ODD_CUT,
    C0PointedDemand,
    c0_width,
    charge_transfers,
)
from .parent_relative_rails import joined_ports
from .reflected_boundary_return import JoinedCutProjection
from .temporal_hashlife_borders import PHYSICAL_GROWTH_CYCLES

if TYPE_CHECKING:
    from collections.abc import Callable

    from .c0_pointed_aperture import PackedC0Point, SuffixGeometry


class RailRead(NamedTuple):
    """Ephemeral receiving ports. Only the two fixed source inlets are cached."""

    tick: int
    current: bytes
    previous: bytes
    cells: int
    states: int
    edges: int
    binding: tuple[int, bytes, bytes]


def select_rail(
    ledger: ResourceLedger,
    receipt: PackedC0Point,
    shape: SuffixGeometry,
    target: int,
    max_cells: int,
    *,
    cold: bool,
) -> RailRead | None:
    from .suffix_return_miter import SuffixReturnRefused, select_suffix_return

    checked = receipt.returned
    aperture = receipt.aperture
    if (
        checked is None
        or checked.period != shape.period
        or aperture.generation != shape.anchor
    ):
        raise ValueError("foreign return chart")
    elapsed = target - shape.anchor
    turns, offset = divmod(elapsed, shape.period)
    used = aperture.charged_cells + checked.transfer_cells if cold else 0
    selected = checked.selection

    def charge(edges: int, pairs: int, cells: int) -> None:
        nonlocal used
        used += cells
        charge_transfers(ledger, edges, pairs, cells)

    if offset == 0 and shape is ODD_CUT:
        # Only the opposite rail supplies the incoming threshold selector.
        current = bytes(aperture.digit(i) for i in range(shape.projection))
        previous = b""
    else:
        if selected is None or selected.offset != offset:
            owner = ledger.register("C0-residual", "observer-scratch")
            try:
                with LedgerReservation(ledger, owner) as scratch:
                    scratch.reserve(nodes=192, entries=1)
                    inlet = bytes(aperture.digit(i) for i in range(shape.inlet))
                    selected = select_suffix_return(
                        ledger,
                        inlet,
                        checked,
                        offset=offset,
                        max_cells=max_cells - used,
                        on_work=charge,
                    )
            except SuffixReturnRefused:
                ledger.bump(keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_REFUSALS)
                return None
        if selected.previous_requires_return and not turns and shape is EVEN_CUT:
            return None
        current, previous = selected.current, selected.previous
    if (
        used > max_cells
        or len(current) != shape.projection
        or int(current[0] >= 5) != PHYSICAL_GROWTH_CYCLES[target % 4][0]
    ):
        raise ValueError("C0 residual left its checked chart")
    if not cold:
        ledger.bump(keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS)
        ledger.bump(keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_HITS)
    ledger.bump(keys.DOUBLE_REVERSE_C0_SUFFIX_TRANSPORTED_TICKS, turns * shape.period)
    return RailRead(
        target,
        current,
        previous,
        used,
        checked.maximum_phase_states,
        checked.edges,
        (target, current, previous),
    )


def joined_projection(tick: int, odd: RailRead, even: RailRead) -> JoinedCutProjection:
    """The upward seam is the predecessor threshold, not a phase marker."""
    if (
        odd.binding != (odd.tick, odd.current, odd.previous)
        or even.binding != (even.tick, even.current, even.previous)
        or tick < ODD_CUT.anchor
        or not tick % 2
        or odd.tick != tick
        or even.tick != tick + 1
        or len(odd.current) != ODD_CUT.projection
        or len(even.current) != EVEN_CUT.projection
        or len(even.previous) != EVEN_CUT.projection
        or odd.cells + even.cells > C0_CELL_CAP
    ):
        raise ValueError("unaligned cut-415 rails")
    growth = PHYSICAL_GROWTH_CYCLES[tick % 4][0]
    prior_quiet = 1 - PHYSICAL_GROWTH_CYCLES[(tick - 1) % 4][0]
    if (
        int(even.previous[0] < 5) != prior_quiet
        or even.current[0] % 2
        or int(odd.current[0] >= 5) != growth
    ):
        raise ValueError("inconsistent physical growth or doubling seam")
    ports = joined_ports(
        odd.current, even.previous, even.current, 414, growth, prior_quiet
    )
    return JoinedCutProjection(
        ODD_CUT.anchor,
        tick,
        c0_width(5, 1, tick - 9),
        414,
        *ports,
        odd.states + even.states,
        odd.edges + even.edges,
    )


def joined_band(
    demand: C0PointedDemand,
    count: int,
    receive: Callable[[C0PointedDemand, int, int], RailRead | None],
) -> tuple[int, ...] | None:
    """Cut before acquisition. The following even projection supplies 415 high digits."""
    if (
        type(demand) is not C0PointedDemand
        or type(count) is not int
        or count <= 0
        or any(type(getattr(demand, f.name)) is not int for f in fields(demand))
        or demand.seed != 1
        or demand.generation < ODD_CUT.anchor
        or not demand.generation % 2
        or demand.position < 0
        or demand.max_steps < 9
        or demand.max_state_bits < 1
    ):
        return None
    t, start = demand.generation, demand.position
    stop = start + count
    width = c0_width(5, 1, t - 9)
    if stop > ODD_CUT.projection and not (width - 415 <= start < stop <= width):
        return None
    odd = receive(
        replace(demand, generation=ODD_CUT.anchor, position=0), t, C0_CELL_CAP
    )
    if odd is None:
        return None
    if odd.tick != t or odd.binding != (t, odd.current, odd.previous):
        raise ValueError("foreign odd source")
    if stop <= ODD_CUT.projection:
        return tuple(odd.current[start:stop])
    even = receive(
        replace(demand, generation=EVEN_CUT.anchor, position=0),
        t + 1,
        C0_CELL_CAP - odd.cells,
    )
    if even is None:
        return None
    cut = joined_projection(t, odd, even)
    y = even.current
    return tuple(
        cut.high_pair[j - cut.position + 1]
        if j >= cut.position - 1
        else y[j] // 2 + 5 * (y[j + 1] & 1)
        for j in range(width - start - 1, width - stop - 1, -1)
    )
