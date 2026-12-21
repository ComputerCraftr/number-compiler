"""Bounded physical acquisition of a single four-tick C0 receiving aperture."""

from __future__ import annotations

import os
from dataclasses import astuple, dataclass, fields, replace
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.metric_keys import double_reverse as _keys
from number_compiler.resources.payload_contracts import (
    PayloadAuditContribution,
    PayloadAuditEntry,
    PayloadAuditStoreBinding,
)

from .packed_c0_aperture import reverse_double_digits
from .pointed_four_tick_digit import four_tick_source_digit, four_tick_source_responses
from .stencil_moore import DIGIT_STENCIL_MOORE
from .temporal_alternating_carry import normalized_t_squared_suffix
from .temporal_hashlife_borders import PHYSICAL_GROWTH_CYCLES, edge_phase
from .temporal_mixed_adic_consumer import source_entry_word

if TYPE_CHECKING:
    from .c0_growing_source import GrowingSourceAnchor
    from .joined_cut_source import RailRead
    from .packed_c0_aperture import PackedC0Aperture
    from .suffix_return_miter import SuffixReturnCheck
    from .temporal_growing_edge import GrowingEdgeResult

C0_CELL_CAP = 8 * 1024 * 1024
_LITERAL_CAP = 4096
_SUFFIX_PERIOD = 576


@dataclass(frozen=True, slots=True)
class SuffixGeometry:
    anchor: int
    cells: int
    inlet: int
    projection: int
    period: int = _SUFFIX_PERIOD
    states: int = 16


# Distinct alignment classes. Each live inlet is issued from the C0 entry
# and checked for closure under every exterior threshold before transport.
_EARLY = SuffixGeometry(2623, 252, 122, 114)
ODD_CUT = SuffixGeometry(9967, 896, 425, 417)
EVEN_CUT = SuffixGeometry(8710, 896, 434, 416, 1728, 18)


def charge_transfers(
    ledger: ResourceLedger, edges: int, pairs: int, cells: int
) -> None:
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_EDGES, edges)
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_PAIRS, pairs)
    ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_CELLS, cells)


def _suffix_geometry(generation: int) -> SuffixGeometry | None:
    for shape in (_EARLY, ODD_CUT):
        if (
            generation >= shape.anchor
            and (generation - shape.anchor) % _SUFFIX_PERIOD == 0
        ):
            return shape
    return None


def c0_width(width: int, phase: int, ticks: int) -> int:
    cycles, tail = divmod(ticks, 4)
    return width + 2 * cycles + sum(PHYSICAL_GROWTH_CYCLES[phase][:tail])


@dataclass(frozen=True, slots=True)
class C0AperturePlan:
    offset: int
    width: int
    phase: int
    halo: int
    pairs: int


def select_c0_aperture(
    width: int, phase: int, ticks: int, stop: int
) -> C0AperturePlan | None:
    """Find the earliest same-parity anchor with sufficient suffix width."""
    best = None
    for first in (ticks % 2, ticks % 2 + 2):
        if first > ticks:
            continue
        current = (phase + first) % 4
        available = c0_width(width, phase, first)
        quiet_first = current in (1, 2)
        halo = stop + ((ticks - first) // 2 + quiet_first) // 2
        jumps = max(0, (halo - available + 2) // 3)
        offset = first + 4 * jumps
        if offset <= ticks and (best is None or offset < best.offset):
            best = C0AperturePlan(
                offset,
                available + 2 * jumps,
                current,
                halo - jumps,
                (ticks - offset) // 2,
            )
    return best


def _work(width: int, phase: int, plan: C0AperturePlan) -> tuple[int, int]:
    cycles, tail = divmod(plan.offset, 4)
    cycle_width = sum(c0_width(width, phase, j) for j in range(4))
    literal = cycles * (cycle_width + 4 * (cycles - 1))
    literal += sum(c0_width(width, phase, 4 * cycles + j) for j in range(tail))
    pairs, odd = divmod(plan.pairs, 2)
    quiet = int(plan.phase in (1, 2))
    lost = pairs * (pairs + quiet) + odd * (pairs + quiet)
    return literal, plan.pairs * plan.halo - lost


class _NativeC0Aperture(Protocol):
    def __call__(
        self,
        source: bytes,
        offset: int,
        width: int,
        phase: int,
        halo: int,
        pairs: int,
        stop: int,
        cap: int,
        /,
    ) -> tuple[bytes, int, int]: ...


def _native() -> _NativeC0Aperture | None:
    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1":
        return None
    run = getattr(reflected_multiply_module(), "cut_aperture", None)
    return cast(_NativeC0Aperture, run) if callable(run) else None


def _native_rail() -> _NativeC0Aperture | None:
    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1":
        return None
    run = getattr(reflected_multiply_module(), "cut_aperture_rail", None)
    return cast(_NativeC0Aperture, run) if callable(run) else None


def _portable(
    source: tuple[int, ...], plan: C0AperturePlan, stop: int, *, retain_source: bool
) -> tuple[bytes, int, int]:
    row = source
    literal = 0
    for _ in range(plan.offset):
        literal += len(row)
        row = reverse_double_digits(row)
    if (
        len(row) != plan.width
        or edge_phase((row[-1], row[-2]), (row[1], row[0])) != plan.phase
    ):
        raise ArithmeticError("physical aperture anchor changed")
    suffix = row[: plan.halo][::-1]
    clipped = 0
    for _ in range(plan.pairs):
        suffix, _ = normalized_t_squared_suffix(suffix)
        clipped += len(suffix)
    if len(suffix) != stop:
        raise ArithmeticError("physical aperture suffix width changed")
    return bytes(suffix[::-1] if retain_source else suffix[:4][::-1]), literal, clipped


@dataclass(frozen=True, slots=True)
class C0PointedAperture:
    digit: int
    width: int
    phase_in: int
    phase_out: int
    prefix_steps: int
    paired_steps: int
    literal_cells: int
    clipped_cells: int
    native: bool
    source_width: int = 0
    source_generation: int = 0
    source_low: bytes = b""
    source_next_low: bytes = b""

    def packet(self, position: int) -> dict[str, int | str]:
        return {
            "position": position,
            "position_unit": "lsd_digit",
            "digit": self.digit,
            "ltgt": int(self.digit >= 5),
            "f5": self.digit % 5,
            "moore_state": DIGIT_STENCIL_MOORE["joint"].classes[self.digit],
            "width": self.width,
            "phase_in": self.phase_in,
            "phase_out": self.phase_out,
            "prefix_steps": self.prefix_steps,
            "paired_steps": self.paired_steps,
            "scope": "source-certified pointed cylinder",
        }


@dataclass(frozen=True, slots=True)
class C0PointedDemand:
    """A physical point and its receiving policy, distinct from action IDs."""

    seed: int
    generation: int
    position: int
    max_steps: int
    max_state_bits: int


def packed_c0_source_demand(demand: C0PointedDemand) -> C0PointedDemand | None:
    """Map an eligible physical suffix point to its common source owner."""
    if (
        type(demand) is not C0PointedDemand
        or any(type(getattr(demand, field.name)) is not int for field in fields(demand))
        or demand.seed != 1
        or not 0 <= demand.generation <= 2 * C0_CELL_CAP
        or (shape := _suffix_geometry(demand.generation)) is None
        or not 0 <= demand.position < shape.projection
    ):
        return None
    return C0PointedDemand(
        demand.seed, shape.anchor, 0, demand.max_steps, demand.max_state_bits
    )


def growing_edge_source_demand(
    demand: C0PointedDemand, count: int
) -> C0PointedDemand | None:
    """Select the checked seed-1 source for an eligible shielded low band."""
    if (
        type(demand) is not C0PointedDemand
        or any(type(getattr(demand, field.name)) is not int for field in fields(demand))
        or type(count) is not int
        or demand.seed != 1
        or demand.generation not in (213, 225)
        or not 0 <= demand.position < demand.position + count <= 7
        or demand.max_steps < 16
        or demand.max_state_bits < 64
    ):
        return None
    return C0PointedDemand(1, 16, 0, demand.max_steps, demand.max_state_bits)


def fits_seed_one_legacy_aperture(demand: C0PointedDemand) -> bool:
    """Keep the existing one-rail path when its prefix and storage fit."""
    if demand.seed != 1 or demand.position < 3 or demand.generation <= demand.max_steps:
        return False
    ticks = demand.generation - 4 - 9
    if demand.position + 1 >= c0_width(5, 1, ticks):
        return False
    plan = select_c0_aperture(5, 1, ticks, demand.position + 1)
    if plan is None or 9 + plan.offset > min(demand.max_steps, _LITERAL_CAP):
        return False
    literal, clipped = _work(5, 1, plan)
    return (
        8 * plan.width <= demand.max_state_bits
        and 19 + literal + clipped <= C0_CELL_CAP
    )


@dataclass(frozen=True, slots=True)
class PackedC0Point:
    aperture: PackedC0Aperture
    returned: SuffixReturnCheck | None

    def snapshot(self) -> tuple[object, ...]:
        aperture = self.aperture
        returned = self.returned
        return (
            tuple(getattr(aperture, field.name) for field in fields(aperture)),
            None if returned is None else astuple(returned),
        )

    def point(self, demand: C0PointedDemand) -> C0PointedAperture | None:
        aperture = self.aperture
        offset = demand.generation - aperture.generation
        if offset and self.returned is None:
            return None
        return C0PointedAperture(
            aperture.digit(demand.position),
            c0_width(aperture.width, aperture.phase, offset),
            aperture.phase,
            aperture.phase,
            aperture.physical_prefix_steps,
            (demand.generation - aperture.physical_prefix_steps) // 2,
            aperture.source_cells,
            aperture.mask_evaluations - aperture.source_cells,
            False,
        )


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


def _growing_cost(point: GrowingEdgePoint) -> int:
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
    return cost


def _result_snapshot(
    point: C0PointedAperture | PackedC0Point | GrowingEdgePoint,
) -> tuple[object, ...]:
    if type(point) is GrowingEdgePoint:
        return point.snapshot()
    if type(point) is PackedC0Point:
        return point.snapshot()
    if type(point) is C0PointedAperture:
        return _point_snapshot(point)
    raise ValueError("foreign C0 point result")


def _point_snapshot(point: C0PointedAperture) -> tuple[object, ...]:
    return (
        point.digit,
        point.width,
        point.phase_in,
        point.phase_out,
        point.prefix_steps,
        point.paired_steps,
        point.literal_cells,
        point.clipped_cells,
        point.native,
        point.source_width,
        point.source_generation,
        point.source_low,
        point.source_next_low,
    )


def _valid_source_rail(point: C0PointedAperture, demand: C0PointedDemand) -> bool:
    shape = (
        point.source_generation == demand.generation - 4
        and len(point.source_low) == demand.position + 2
        and point.source_width > len(point.source_low)
        and c0_width(point.source_width, point.phase_out, 4) == point.width
        and all(digit <= 9 for digit in point.source_low)
    )
    if not shape:
        return False
    index = demand.position
    cells = tuple(point.source_low[index - 3 : index + 2])
    return len(cells) == 5 and four_tick_source_digit(cells) == point.digit


def _audit_point(ledger: object, root: object) -> PayloadAuditContribution:
    if type(root) is not C0PointedOwner or ledger is not root.ledger:
        raise ValueError("foreign C0 aperture owner")
    return root.audit_payloads()


def _c0_native_policy() -> tuple[str | None, str | None]:
    return (
        os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"),
        os.environ.get("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"),
    )


class C0PointedOwner:
    """Retain a completed source-bound observation in the compiler's LRU."""

    def __init__(
        self,
        demand: C0PointedDemand,
        *,
        max_nodes: int | None,
        max_cache_entries: int | None,
    ) -> None:
        self.demand = demand
        self._native_policy = _c0_native_policy()
        self._demand_snapshot = (
            demand.seed,
            demand.generation,
            demand.position,
            demand.max_steps,
            demand.max_state_bits,
        )
        self.ledger = ResourceLedger(max_nodes, max_cache_entries)
        owner = self.ledger.register("C0-point-result", "observation-result")
        demand_limbs = sum(
            max(1, (value.bit_length() + 63) // 64)
            for value in (
                demand.seed,
                demand.generation,
                demand.position,
                demand.max_steps,
                demand.max_state_bits,
            )
        )

        def point_cost(
            _key: int, point: C0PointedAperture | PackedC0Point | GrowingEdgePoint
        ) -> int:
            if type(point) is GrowingEdgePoint:
                return _growing_cost(point) + demand_limbs
            if type(point) is PackedC0Point:
                # Fixed records and seals, plus the actual packed digit payload.
                payload = len(point.aperture.packed_digits)
                if point.returned is not None and point.returned.selection is not None:
                    selection = point.returned.selection
                    payload += len(selection.current) + len(selection.previous) + 128
                return 96 + demand_limbs + (payload + 7) // 8
            if type(point) is C0PointedAperture:
                return (
                    15
                    + demand_limbs
                    + (len(point.source_low) + len(point.source_next_low) + 7) // 8
                )
            raise ValueError("foreign C0 point result")

        self._result: OwnedMemo[
            int, C0PointedAperture | PackedC0Point | GrowingEdgePoint
        ] = OwnedMemo(
            self.ledger,
            owner,
            node_cost=point_cost,
        )
        self._issued: tuple[object, ...] | None = None
        self._growing_scratch_owner: int | None = None
        self._audit_result = self._result.audit_snapshot().container
        self.ledger.register_execution_root(self)
        self.ledger.register_payload_audit_contract(
            self,
            "double_reverse",
            (
                PayloadAuditStoreBinding(
                    owner, "_audit_result", "observation-result", ("demand",)
                ),
            ),
            _audit_point,
        )

    def audit_payloads(self) -> PayloadAuditContribution:
        memo = self._result
        account = self.ledger.account_status(memo.owner)
        demand = self.demand
        if (
            type(demand) is not C0PointedDemand
            or self._demand_snapshot
            != (
                demand.seed,
                demand.generation,
                demand.position,
                demand.max_steps,
                demand.max_state_bits,
            )
            or memo.ledger is not self.ledger
            or memo.audit_snapshot().container is not self._audit_result
            or account.container_identity != id(self._audit_result)
            or account.disposed
            or memo.audit_snapshot().dynamic_nodes != account.nodes
            or account.entries != len(memo)
        ):
            raise ValueError("invalid C0 aperture ledger binding")
        approved: list[PayloadAuditEntry] = []
        invalid: list[PayloadAuditEntry] = []
        for key, point in memo.items():
            valid = key == 0 and _result_snapshot(point) == self._issued
            entries = (
                PayloadAuditEntry(memo.owner, key),
                PayloadAuditEntry(memo.owner, point),
            )
            (approved if valid else invalid).extend(entries)
        return PayloadAuditContribution(tuple(approved), tuple(invalid))

    def _checked_cached(
        self,
    ) -> C0PointedAperture | PackedC0Point | GrowingEdgePoint | None:
        if self._demand_snapshot != (
            self.demand.seed,
            self.demand.generation,
            self.demand.position,
            self.demand.max_steps,
            self.demand.max_state_bits,
        ):
            raise ValueError("C0 point source binding changed")
        point = self._result.get(0)
        if point is not None and _result_snapshot(point) != self._issued:
            raise ValueError("C0 point receipt is stale or altered")
        return point

    def validate_retained_rail(self, receipt: PackedC0Point) -> None:
        """The published snapshot binds packed bytes and miter as one receipt."""
        if self._checked_cached() is not receipt:
            raise ValueError("foreign or revoked C0 rail")

    def _publish(
        self, point: C0PointedAperture | PackedC0Point | GrowingEdgePoint
    ) -> None:
        snapshot = _result_snapshot(point)
        try:
            self._result[0] = point
        except BlockContextBudgetExceeded:
            # The result still belongs to the exact current request.
            return
        self._issued = snapshot
        self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_PUBLICATIONS)

    def acquire_packed(self, demand: C0PointedDemand) -> C0PointedAperture | None:
        """Read only an issued suffix point in the authenticated return chart."""
        if packed_c0_source_demand(demand) != self.demand:
            return None
        cached = self._checked_cached()
        if cached is not None:
            if type(cached) is not PackedC0Point:
                raise ValueError("packed C0 point requires its source binding")
            self.ledger.check_capacity(nodes=0, entries=0)
            point = cached.point(demand)
            if point is not None:
                self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS)
                if demand.generation != self.demand.generation:
                    self.ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_HITS)
                    self.ledger.bump(
                        _keys.DOUBLE_REVERSE_C0_SUFFIX_TRANSPORTED_TICKS,
                        demand.generation - self.demand.generation,
                    )
            return point

        shape = _suffix_geometry(self.demand.generation)
        if shape is None:
            raise ValueError("unbound packed source geometry")
        receipt = self._issue_packed(shape, None, C0_CELL_CAP)
        return None if receipt is None else receipt.point(demand)

    def acquire_rail(
        self, target: int, max_cells: int, *, window: tuple[int, int] | None = None
    ) -> RailRead | None:
        """Acquire one selected position of a certified, source-bound rail."""
        from .joined_cut_source import select_rail

        if self.demand.generation == 16:
            return self._acquire_growing_rail(target, max_cells, window)

        shape = EVEN_CUT if self.demand.generation == EVEN_CUT.anchor else ODD_CUT
        if window is not None and (
            type(window) is not tuple
            or len(window) != 2
            or any(type(i) is not int for i in window)
            or not 0 <= window[0] < window[1] <= shape.projection
        ):
            return None
        if (
            self.demand.seed != 1
            or self.demand.position != 0
            or self.demand.generation != shape.anchor
            or type(target) is not int
            or type(max_cells) is not int
            or target < shape.anchor
            or (target - shape.anchor) % 2
            or not 0 < max_cells <= C0_CELL_CAP
        ):
            return None
        self.ledger.check_capacity(nodes=0, entries=0)
        cached = self._checked_cached()
        if cached is None:
            offset = (target - shape.anchor) % shape.period
            cached = self._issue_packed(shape, offset, max_cells)
            if cached is None:
                return None
            cold = True
        else:
            cold = False
        if type(cached) is not PackedC0Point or cached.returned is None:
            return None
        return select_rail(
            self, cached, shape, target, max_cells, cold=cold, window=window
        )

    def validate_growing_continuation(self, receipt: GrowingEdgePoint) -> None:
        """Accept only this owner's retained and unchanged action receipt."""
        if (
            type(receipt) is not GrowingEdgePoint
            or self._checked_cached() is not receipt
        ):
            raise ValueError("foreign or revoked growing-edge continuation")

    def _acquire_growing_rail(
        self, target: int, max_cells: int, window: tuple[int, int] | None
    ) -> RailRead | None:
        from .c0_growing_source import checked_seed1_growing_anchor
        from .joined_cut_source import RailRead
        from .temporal_growing_edge import finite_growing_edge
        from .temporal_hashlife_borders import outer_digits

        if (
            type(self.demand) is not C0PointedDemand
            or any(
                type(getattr(self.demand, field.name)) is not int
                for field in fields(self.demand)
            )
            or type(target) is not int
            or type(max_cells) is not int
            or not 0 < max_cells <= C0_CELL_CAP
            or type(window) is not tuple
            or len(window) != 2
            or any(type(value) is not int for value in window)
            or not 0 <= window[0] < window[1] <= 7
        ):
            return None
        query = replace(self.demand, generation=target, position=window[0])
        if growing_edge_source_demand(query, window[1] - window[0]) != self.demand:
            return None
        # Every finite action retains 8-byte decimal windows; a narrower
        # per-state limit is an exact refusal, not permission to truncate.
        if self.demand.max_state_bits < 64:
            return None
        self.ledger.check_capacity(nodes=0, entries=0)
        cached = self._checked_cached()
        if cached is not None and type(cached) is not GrowingEdgePoint:
            raise ValueError("growing-edge source has a foreign receipt")
        used = 0
        if cached is None:
            anchor = checked_seed1_growing_anchor()
            if (
                anchor.peak_bits > self.demand.max_state_bits
                or anchor.source_cells >= max_cells
            ):
                return None
            used = anchor.source_cells
        else:
            self.validate_growing_continuation(cached)
            anchor = cached.anchor

        def advance(
            states: frozenset[bytes], tick: int, edge: int, steps: int
        ) -> GrowingEdgeResult | None:
            nonlocal used
            if self._growing_scratch_owner is None:
                self._growing_scratch_owner = self.ledger.register(
                    "C0-growing-edge-scratch", "observer-scratch"
                )
            try:
                with LedgerReservation(
                    self.ledger, self._growing_scratch_owner
                ) as scratch:
                    # The action enforces at most six states and 512 local
                    # steps. Include copies, temporary outputs and packed runs.
                    scratch.reserve(nodes=2048, entries=1)
                    result = finite_growing_edge(
                        states,
                        tick,
                        edge,
                        steps,
                        max_work=max_cells - used,
                        max_states=6,
                    )
            except BlockContextBudgetExceeded:
                return None
            except ValueError as exc:
                if str(exc) == "moving-edge relation exceeds its work budget":
                    return None
                raise
            used += result.work_units
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_GROWING_EDGE_ACTIONS)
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
            ):
                raise ValueError("growing-edge first action lost its source contract")
            cached = GrowingEdgePoint(anchor, first, None)
            self._publish(cached)
        if target == 225 and cached.second is None:
            second = advance(
                cached.first.states, cached.first.tick, cached.first.edge, 12
            )
            if second is None:
                return None
            if (
                second.tick != 225
                or second.edge != -56
                or second.states != cached.first.states
                or second.left.length != 6
                or second.right.length != 6
            ):
                raise ValueError("growing-edge continuation lost its source contract")
            cached = GrowingEdgePoint(cached.anchor, cached.first, second)
            self._publish(cached)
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

    def _issue_packed(
        self, shape: SuffixGeometry, capture: int | None, max_cells: int
    ) -> PackedC0Point | None:
        from .packed_c0_aperture import PackedC0Aperture, issue_packed_c0_aperture

        self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_ACQUISITIONS)
        from .diagonal_c0_aperture import diagonal_kernel, issue_diagonal_inlet

        diagonal = (
            diagonal_kernel()
            if capture is not None
            and (shape is ODD_CUT or shape is EVEN_CUT)
            and self.demand.max_state_bits >= 4096
            else None
        )
        if diagonal is not None:
            # No fallback after a started native contraction: a budget
            # refusal must not silently restart the old chronological sweep.
            aperture = issue_diagonal_inlet(
                self.demand, shape, self.ledger, max_cells, diagonal
            )
        else:
            aperture = issue_packed_c0_aperture(
                self.demand.seed,
                self.demand.generation,
                retained_cells=shape.cells,
                fused=capture is not None,
                max_cells=max_cells,
                max_steps=self.demand.max_steps,
                max_state_bits=self.demand.max_state_bits,
                ledger=self.ledger,
            )
        if aperture is None:
            return None
        if (
            type(aperture) is not PackedC0Aperture
            or aperture.seed != self.demand.seed
            or aperture.generation != self.demand.generation
            or aperture.source_generation != 9
            or aperture.phase != shape.anchor % 4
            or aperture.width != c0_width(5, 1, shape.anchor - 9)
            or aperture.digit_count < shape.inlet
        ):
            raise ValueError("packed C0 aperture lost its physical source binding")
        ledger = self.ledger
        ledger.bump(_keys.DOUBLE_REVERSE_C0_PACKED_PHYSICAL_SPAN, aperture.generation)
        ledger.bump(
            _keys.DOUBLE_REVERSE_C0_PACKED_FULL_PREFIX, aperture.physical_prefix_steps
        )
        ledger.bump(
            _keys.DOUBLE_REVERSE_C0_PACKED_CHARGED_CELLS, aperture.charged_cells
        )
        if aperture.charged_cells >= max_cells:
            return None
        checked = self._verify_suffix_return(aperture, shape, capture, max_cells)
        if capture is not None and checked is None:
            return None
        receipt = PackedC0Point(aperture, checked)
        self._publish(receipt)
        return receipt

    def acquire_packed_band(
        self, demand: C0PointedDemand, count: int
    ) -> tuple[int, ...] | None:
        """Read a units-first band from one authenticated suffix acquisition."""
        if (
            packed_c0_source_demand(demand) != self.demand
            or type(count) is not int
            or count < 1
            or demand.position < 0
            or (shape := _suffix_geometry(demand.generation)) is None
            or demand.position + count > shape.projection
        ):
            return None
        point = self.acquire_packed(demand)
        if point is None:
            return None
        receipt = self._checked_cached()
        if type(receipt) is not PackedC0Point:
            # The current resource policy did not retain the source receipt.
            return None
        if receipt.point(demand) != point:
            raise ValueError("packed C0 band lost its source binding")
        return tuple(
            receipt.aperture.digit(position)
            for position in range(demand.position, demand.position + count)
        )

    def _verify_suffix_return(
        self,
        aperture: PackedC0Aperture,
        shape: SuffixGeometry,
        capture: int | None,
        max_cells: int,
    ) -> SuffixReturnCheck | None:
        from .suffix_return_miter import SuffixReturnRefused, check_suffix_return

        def charge(edges: int, pairs: int, cells: int) -> None:
            charge_transfers(self.ledger, edges, pairs, cells)

        owner = self.ledger.register("C0-suffix-inlet", "observer-scratch")
        try:
            with LedgerReservation(self.ledger, owner) as scratch:
                scratch.reserve(nodes=128, entries=1)
                inlet = bytes(
                    aperture.digit(position) for position in range(shape.inlet)
                )
                checked = check_suffix_return(
                    self.ledger,
                    inlet,
                    period=shape.period,
                    capture_offset=capture,
                    demand=shape.projection,
                    max_states=shape.states,
                    max_edges=16_000,
                    max_passes=3,
                    max_cells=max_cells - aperture.charged_cells,
                    on_work=charge,
                )
                del inlet
        except (BlockContextBudgetExceeded, SuffixReturnRefused):
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_REFUSALS)
            return None
        finally:
            self.ledger.mark_disposed(owner)
        if (
            checked.period != shape.period
            or checked.projected_digits != shape.projection
            or checked.quiet_first != 1 - PHYSICAL_GROWTH_CYCLES[aperture.phase][0]
        ):
            raise ValueError("C0 suffix return left its physical growth chart")
        self.ledger.bump(_keys.DOUBLE_REVERSE_C0_SUFFIX_RETURNS_ISSUED)
        return checked

    @property
    def has_result(self) -> bool:
        """Permit LRU retention only after the result was published."""
        return bool(self._result)

    def matches(
        self,
        demand: C0PointedDemand,
        max_nodes: int | None,
        max_cache_entries: int | None,
    ) -> bool:
        """Bind the current receiving source and both storage limits."""
        return (
            self.demand == demand
            and self._native_policy == _c0_native_policy()
            and self.ledger.max_nodes == max_nodes
            and self.ledger.max_cache_entries == max_cache_entries
        )

    def acquire(
        self,
        demand: C0PointedDemand,
        *,
        retain_source: bool = False,
        source_width: int | None = None,
    ) -> C0PointedAperture | None:
        """Recheck the receiving demand and publish only a completed point."""
        if source_width is not None and type(source_width) is not int:
            raise ValueError("C0 source aperture does not match its physical guard")
        if (
            type(demand) is not C0PointedDemand
            or any(
                type(value) is not int
                for value in (
                    demand.seed,
                    demand.generation,
                    demand.position,
                    demand.max_steps,
                    demand.max_state_bits,
                )
            )
            or demand != self.demand
        ):
            raise ValueError("C0 point requires its original source and guards")
        point = self._checked_cached()
        if point is not None and type(point) is not C0PointedAperture:
            raise ValueError("physical C0 rail requires its exact point binding")
        if point is not None and (not retain_source or point.source_low):
            if (
                self.ledger.max_nodes is not None
                and self.ledger.nodes > self.ledger.max_nodes
            ) or (
                self.ledger.max_cache_entries is not None
                and self.ledger.entries > self.ledger.max_cache_entries
            ):
                raise BlockContextBudgetExceeded(
                    "C0 point storage exceeds current budget"
                )
            if source_width is not None and point.source_width != source_width:
                raise ValueError("C0 source aperture does not match its physical guard")
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS)
            return point
        self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_ACQUISITIONS)
        if retain_source:
            point = c0_pointed_aperture(
                demand.seed,
                demand.generation,
                demand.position,
                max_steps=demand.max_steps,
                max_state_bits=demand.max_state_bits,
                ledger=self.ledger,
                retain_source=True,
            )
        else:
            point = c0_pointed_aperture(
                demand.seed,
                demand.generation,
                demand.position,
                max_steps=demand.max_steps,
                max_state_bits=demand.max_state_bits,
                ledger=self.ledger,
            )
        if point is not None:
            if (retain_source or point.source_low) and not _valid_source_rail(
                point, demand
            ):
                raise ValueError("C0 source aperture does not match its physical guard")
            if source_width is not None and point.source_width != source_width:
                raise ValueError("C0 source aperture does not match its physical guard")
            self._publish(point)
        return point

    def paired_source_views(
        self, demand: C0PointedDemand, source_width: int
    ) -> tuple[memoryview, memoryview, int, int] | None:
        """Read one issued physical suffix in its two exact orientations.

        The reverse prefix is padded: it is not a claim about the independent
        high end of the original source or the normalized product.
        """
        point = self.acquire(demand, retain_source=True, source_width=source_width)
        if point is None or not point.source_low:
            return None
        if type(source_width) is not int or source_width != point.source_width:
            raise ValueError("C0 source aperture does not match its physical guard")
        digits = memoryview(point.source_low)
        index = demand.position
        fifth = point.source_low[index + 1]
        return digits[::-1], digits, fifth, fifth // 5

    def advance_source_pair(
        self, demand: C0PointedDemand, source_width: int
    ) -> tuple[int, bytes] | None:
        """Advance only the issued low rail through its next two physical ticks."""
        views = self.paired_source_views(demand, source_width)
        if views is None:
            return None
        point = self._checked_cached()
        if type(point) is not C0PointedAperture or not point.source_low:
            return None
        if point.source_next_low:
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_RAIL_PAIR_HITS)
            return c0_width(source_width, point.phase_out, 2), point.source_next_low
        suffix = views[0]
        if point.literal_cells + point.clipped_cells + 2 * len(suffix) > C0_CELL_CAP:
            return None
        owner = self.ledger.register("C0-point-pair", "observer-scratch")
        with LedgerReservation(self.ledger, owner) as scratch:
            scratch.reserve(nodes=6 * len(suffix) + 128)
            next_suffix, _ = normalized_t_squared_suffix(tuple(suffix))
            next_low = bytes(reversed(next_suffix))
            self.ledger.bump(
                _keys.DOUBLE_REVERSE_C0_RAIL_PAIR_CELLS, 2 * len(next_suffix)
            )
            updated = replace(point, source_next_low=next_low)
            try:
                self._result[0] = updated
            except BlockContextBudgetExceeded:
                pass
            else:
                self._issued = _point_snapshot(updated)
            return c0_width(source_width, point.phase_out, 2), next_low


def c0_pointed_aperture(
    seed: int,
    generation: int,
    position: int,
    *,
    max_steps: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    retain_source: bool = False,
) -> C0PointedAperture | None:
    """Issue a four-cell invariant digit or a source-selected five-cell digit."""
    if position < 3 or generation < 4 or generation > 2 * C0_CELL_CAP:
        return None
    admission_ticks = min(64, max_steps, generation - 4)
    admission_bits = min(4096, max_state_bits)
    if seed.bit_length() > max_state_bits:
        if retain_source:
            ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BUDGET_REFUSALS)
        return None
    # An admission step can add at most one decimal digit. Reserve the
    # transient digit lists and integer operands before opening the seed.
    admission_width = (
        min(admission_bits // 3, seed.bit_length() // 3 + admission_ticks) + 1
    )
    owner = ledger.register("C0-point-aperture", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        scratch.reserve(nodes=128 + 6 * admission_width)
        if seed.bit_length() <= admission_bits:
            issued = source_entry_word(
                seed, admission_ticks, max_state_bits=admission_bits
            )
        else:
            if not retain_source:
                return None
            # Removing decimal zeros before the first reversal is exact. The
            # original physical input still obeys the caller's state and
            # packed-cell bounds; the successor obeys the unchanged inner cap.
            if admission_ticks == 0:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BUDGET_REFUSALS)
                return None
            # Three binary bits fit below one decimal digit: 2**3 < 10.
            width_bound = (seed.bit_length() + 2) // 3
            if width_bound > C0_CELL_CAP or 8 * width_bound > max_state_bits:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BOUND_REFUSALS)
                return None
            if seed % 10:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_GUARD_REFUSALS)
                return None
            scratch.reserve(nodes=6 * max(0, width_bound - admission_width))
            try:
                word = str(seed)
            except ValueError:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_CONVERSION_LIMIT_REFUSALS)
                return None
            ledger.bump(_keys.DOUBLE_REVERSE_C0_ZERO_SOURCE_DIGITS, len(word))
            trimmed = word.rstrip("0")
            inner_width = (admission_bits + 2) // 3
            if len(trimmed) > inner_width:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_INNER_LIMIT_REFUSALS)
                return None
            try:
                first = 2 * int(trimmed[::-1])
            except ValueError:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_CONVERSION_LIMIT_REFUSALS)
                return None
            if first.bit_length() > admission_bits:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_INNER_LIMIT_REFUSALS)
                return None
            normalized = source_entry_word(
                first, admission_ticks - 1, max_state_bits=admission_bits
            )
            if normalized is None:
                return None
            initial, source, work = normalized
            issued = (
                replace(initial, generation=initial.generation + 1),
                source,
                work + len(word),
            )
        if issued is None:
            return None
        entry, source, admission = issued
        ticks = generation - 4 - entry.generation
        stop = position + 1 + retain_source
        if stop >= c0_width(len(source), entry.phase, ticks):
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_GUARD_REFUSALS)
            return None
        plan = select_c0_aperture(len(source), entry.phase, ticks, stop)
        if plan is None:
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_GUARD_REFUSALS)
            return None
        if entry.generation + plan.offset > max_steps:
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BUDGET_REFUSALS)
            return None
        if entry.generation + plan.offset > _LITERAL_CAP:
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_INNER_LIMIT_REFUSALS)
            return None
        # Eight bits per packed cell, including physical leading zero room.
        if 8 * plan.width > max_state_bits:
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BUDGET_REFUSALS)
            return None
        literal, clipped = _work(len(source), entry.phase, plan)
        if admission + literal + clipped > C0_CELL_CAP:
            if retain_source:
                ledger.bump(_keys.DOUBLE_REVERSE_C0_SOURCE_BUDGET_REFUSALS)
            return None
        # Reserve the portable peak as well as the native buffers. Tuple
        # cells and the two directional passes may coexist during clipping.
        scratch.reserve(nodes=128 + 6 * plan.width)
        native = _native_rail() if retain_source else _native()
        result = (
            _portable(source, plan, stop, retain_source=retain_source)
            if native is None
            else native(
                bytes(source),
                plan.offset,
                plan.width,
                plan.phase,
                plan.halo,
                plan.pairs,
                stop,
                C0_CELL_CAP - admission,
            )
        )
        low, front, suffix = result
        if (
            front != literal
            or suffix != clipped
            or len(low) != (stop if retain_source else 4)
            or any(cell > 9 for cell in low)
        ):
            raise ArithmeticError(
                "C0 aperture did not satisfy its admitted work and extent"
            )
        if retain_source:
            cells = low[position - 3 : position + 2]
            selected = four_tick_source_digit(
                (cells[0], cells[1], cells[2], cells[3], cells[4])
            )
        else:
            lower, upper = four_tick_source_responses((low[0], low[1], low[2], low[3]))
            if lower != upper:
                return None
            selected = lower
        return C0PointedAperture(
            selected,
            c0_width(len(source), entry.phase, ticks + 4),
            plan.phase,
            (entry.phase + ticks + 4) % 4,
            entry.generation + plan.offset,
            plan.pairs + 2,
            admission + front,
            suffix,
            native is not None,
            c0_width(len(source), entry.phase, ticks) if retain_source else 0,
            generation - 4 if retain_source else 0,
            low if retain_source else b"",
        )
