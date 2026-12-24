"""Source admission, accounting and continuation for growing C0 rails."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import astuple, dataclass, replace
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.resources.metric_keys import double_reverse as _keys

from .c0_demand import C0_CELL_CAP, C0PointedDemand

if TYPE_CHECKING:
    from .c0_growing_source import GrowingSourceAnchor
    from .c0_pointed_aperture import C0PointedOwner
    from .joined_cut_source import RailRead
    from .temporal_growing_edge import GrowingEdgeResult


def growing_edge_source_demand(
    demand: C0PointedDemand, count: int
) -> C0PointedDemand | None:
    """Select the checked seed-1 source for an eligible shielded low band."""

    if (
        not C0PointedDemand.exact(demand)
        or type(count) is not int
        or demand.seed != 1
        or demand.generation not in (213, 225)
        or not 0 <= demand.position < demand.position + count <= 7
        or demand.max_steps < 16
        or demand.max_state_bits < 64
    ):
        return None
    return C0PointedDemand(1, 16, 0, demand.max_steps, demand.max_state_bits)


@dataclass(frozen=True, slots=True)
class GrowingEdgePoint:
    """Owner-bound continuation; both source hops remain jointly retained."""

    anchor: GrowingSourceAnchor
    first: GrowingEdgeResult
    second: GrowingEdgeResult | None

    def snapshot(self) -> tuple[object, ...]:
        return (
            astuple(self.anchor),
            astuple(self.first),
            None if self.second is None else astuple(self.second),
        )


def growing_cost(point: GrowingEdgePoint) -> int:
    # Each explicit state, compact carry run, and fixed record is charged.
    cost = 128 + len(point.anchor.digits)
    for result in (point.first, point.second):
        if result is None:
            continue
        cost += 32 + sum(8 + len(row) for row in result.states)
        cost += sum(8 + len(row) for row in result.previous_states)
        for stream in (result.left, result.right):
            cost += 8 + sum(
                24 + (run.word.bit_length() + 7) // 8 for run in stream.runs
            )
        if result.faces is not None:
            cost += 8 + sum(24 + len(run.frames) for run in result.faces.runs)
    return cost


def source_packed_tap(owner: C0PointedOwner, tick: int) -> int:
    """Read the retained predecessor/tap facet at one physical tick.

    The three-run bound is specific to the two admitted source actions. This
    authenticates the two decimal digits, not a packed H-cell crop or phase.
    """
    from .c0_pointed_aperture import C0PointedOwner

    if type(owner) is not C0PointedOwner:
        raise ValueError("moving-edge source owner is foreign")
    if type(tick) is not int:
        raise ValueError("moving-edge tick must be an integer")
    owner.ledger.check_capacity(nodes=0, entries=0)
    point = owner.checked_receipt()
    if type(point) is not GrowingEdgePoint:
        raise ValueError("moving-edge source has no retained action")
    owner.validate_growing_continuation(point)
    if point.anchor.tick <= tick < point.first.tick:
        action, start = point.first, point.anchor.tick
    elif point.second is not None and point.first.tick <= tick < point.second.tick:
        action, start = point.second, point.first.tick
    else:
        raise ValueError("moving-edge tick is outside the retained action")
    faces = action.faces
    if faces is None or len(faces.runs) > 3 or faces.length != action.tick - start:
        raise ValueError("moving-edge source lacks a bounded face stream")
    return faces.packed_tap(tick - start)


def acquire_growing_rail(
    owner: C0PointedOwner,
    target: int,
    max_cells: int,
    window: tuple[int, int] | None,
    scratch_owner: int,
    publish: Callable[[GrowingEdgePoint], None],
) -> RailRead | None:
    from .c0_growing_source import GROWING_ANCHOR_CELLS, checked_seed1_growing_anchor
    from .joined_cut_source import RailRead
    from .temporal_growing_edge import finite_growing_edge
    from .temporal_hashlife_borders import outer_digits

    if (
        not C0PointedDemand.exact(owner.demand)
        or type(target) is not int
        or type(max_cells) is not int
        or not 0 < max_cells <= C0_CELL_CAP
        or type(window) is not tuple
        or len(window) != 2
        or any(type(value) is not int for value in window)
        or not 0 <= window[0] < window[1] <= 7
    ):
        return None
    query = replace(owner.demand, generation=target, position=window[0])
    if growing_edge_source_demand(query, window[1] - window[0]) != owner.demand:
        return None
    # Every finite action retains 8-byte decimal windows; a narrower
    # per-state limit is an exact refusal, not permission to truncate.
    if owner.demand.max_state_bits < 64:
        return None
    owner.ledger.check_capacity(nodes=0, entries=0)
    cached = owner.checked_receipt()
    if cached is not None and type(cached) is not GrowingEdgePoint:
        raise ValueError("growing-edge source has a foreign receipt")
    used = 0
    if cached is None:
        if max_cells <= GROWING_ANCHOR_CELLS:
            return None
        anchor = checked_seed1_growing_anchor()
        if (
            anchor.peak_bits > owner.demand.max_state_bits
            or anchor.source_cells >= max_cells
        ):
            return None
        used = anchor.source_cells
    else:
        owner.validate_growing_continuation(cached)
        anchor = cached.anchor

    def advance(
        states: frozenset[bytes], tick: int, edge: int, steps: int
    ) -> GrowingEdgeResult | None:
        nonlocal used
        try:
            with LedgerReservation(owner.ledger, scratch_owner) as scratch:
                # Fixed workspace covers the six-state envelope and the
                # three simultaneous period checks. Charge two copies of
                # each seven-byte face frame plus the two bit buffers before
                # starting the action, even if it later compresses a cycle.
                scratch.reserve(nodes=2048 + 16 * steps, entries=1)
                result = finite_growing_edge(
                    states,
                    tick,
                    edge,
                    steps,
                    max_work=max_cells - used,
                    max_states=6,
                    capture_faces=True,
                )
        except BlockContextBudgetExceeded:
            return None
        except ValueError as exc:
            if str(exc) == "moving-edge relation exceeds its work budget":
                return None
            raise
        used += result.work_units
        owner.ledger.bump(_keys.DOUBLE_REVERSE_C0_GROWING_EDGE_ACTIONS)
        return result

    if cached is None:
        first = advance(frozenset((anchor.digits,)), anchor.tick, anchor.edge, 197)
        if first is None:
            return None
        if (
            first.tick != 213
            or first.edge != -53
            or not first.envelope_verified
            or first.certified_periods != 15
            or first.left.length != 98
            or first.right.length != 99
            or first.faces is None
            or first.faces.length != 197
        ):
            raise ValueError("growing-edge first action lost its source contract")
        cached = GrowingEdgePoint(anchor, first, None)
        publish(cached)
    if target == 225 and cached.second is None:
        second = advance(cached.first.states, cached.first.tick, cached.first.edge, 12)
        if second is None:
            return None
        if (
            second.tick != 225
            or second.edge != -56
            or second.states != cached.first.states
            or second.left.length != 6
            or second.right.length != 6
            or second.faces is None
            or second.faces.length != 12
        ):
            raise ValueError("growing-edge continuation lost its source contract")
        cached = GrowingEdgePoint(cached.anchor, cached.first, second)
        publish(cached)
    result = cached.first if target == 213 else cached.second
    if result is None:
        raise ValueError("growing-edge continuation was not issued")
    digits = result.common_prefix()
    if len(digits) < window[1]:
        return None
    current = digits[window[0] : window[1]]
    units = digits[0]
    # The even-tick previous face is edge-oriented, not units-oriented;
    # this low-band route does not consume or advertise that face.
    previous = b""
    start = window[0]
    prior_units = outer_digits((anchor.phase + target - 1 - anchor.tick) % 4)[1]
    binding = (target, current, previous, start, 0, units, prior_units)
    return RailRead(
        target,
        current,
        previous,
        used,
        len(result.states),
        result.work_units,
        start,
        0,
        units,
        prior_units,
        binding,
    )
