"""Bounded physical acquisition of a single four-tick C0 receiving aperture."""

from __future__ import annotations

import os
from dataclasses import dataclass
from typing import Protocol, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.metric_keys import double_reverse as _keys

from .pointed_four_tick_digit import four_tick_source_responses
from .stencil_moore import DIGIT_STENCIL_MOORE
from .temporal_alternating_carry import normalized_t_squared_suffix
from .temporal_hashlife_borders import PHYSICAL_GROWTH_CYCLES, edge_phase
from .temporal_mixed_adic_consumer import source_entry_word

_CELL_CAP = 8 * 1024 * 1024
_LITERAL_CAP = 4096


def _width(width: int, phase: int, ticks: int) -> int:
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
        available = _width(width, phase, first)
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
    cycle_width = sum(_width(width, phase, j) for j in range(4))
    literal = cycles * (cycle_width + 4 * (cycles - 1))
    literal += sum(_width(width, phase, 4 * cycles + j) for j in range(tail))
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


def _portable(
    source: tuple[int, ...], plan: C0AperturePlan, stop: int
) -> tuple[bytes, int, int]:
    row = source
    literal = 0
    for _ in range(plan.offset):
        literal += len(row)
        carry = 0
        output: list[int] = []
        for digit in reversed(row):
            carry, emitted = divmod(2 * digit + carry, 10)
            output.append(emitted)
        if carry:
            output.append(carry)
        row = tuple(output)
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
    return bytes(suffix[:4][::-1]), literal, clipped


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
        self._result: OwnedMemo[int, C0PointedAperture] = OwnedMemo(
            self.ledger, owner, nodes_per_entry=16 + demand_limbs
        )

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
            and self.ledger.max_nodes == max_nodes
            and self.ledger.max_cache_entries == max_cache_entries
        )

    def acquire(self, demand: C0PointedDemand) -> C0PointedAperture | None:
        """Recheck the receiving demand and publish only a completed point."""
        if type(demand) is not C0PointedDemand or demand != self.demand:
            raise ValueError("C0 point requires its original source and guards")
        point = self._result.get(0)
        if point is not None:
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
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS)
            return point
        self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_ACQUISITIONS)
        point = c0_pointed_aperture(
            demand.seed,
            demand.generation,
            demand.position,
            max_steps=demand.max_steps,
            max_state_bits=demand.max_state_bits,
            ledger=self.ledger,
        )
        if point is not None:
            try:
                self._result[0] = point
            except BlockContextBudgetExceeded:
                # The exact result still belongs to the current request.
                return point
            self.ledger.bump(_keys.DOUBLE_REVERSE_C0_POINT_PUBLICATIONS)
        return point


def c0_pointed_aperture(
    seed: int,
    generation: int,
    position: int,
    *,
    max_steps: int,
    max_state_bits: int,
    ledger: ResourceLedger,
) -> C0PointedAperture | None:
    """Issue the demanded digit if four checked physical cells suffice."""
    if position < 3 or generation < 4 or generation > 2 * _CELL_CAP:
        return None
    admission_ticks = min(64, max_steps, generation - 4)
    admission_bits = min(4096, max_state_bits)
    if seed.bit_length() > admission_bits:
        return None
    # An admission step can add at most one decimal digit. Reserve the
    # transient digit lists and integer operands before opening the seed.
    admission_width = (
        min(admission_bits // 3, seed.bit_length() // 3 + admission_ticks) + 1
    )
    owner = ledger.register("C0-point-aperture", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        scratch.reserve(nodes=128 + 6 * admission_width)
        issued = source_entry_word(
            seed,
            admission_ticks,
            max_state_bits=admission_bits,
        )
        if issued is None:
            return None
        entry, source, admission = issued
        ticks = generation - 4 - entry.generation
        stop = position + 1
        if stop >= _width(len(source), entry.phase, ticks):
            return None
        plan = select_c0_aperture(len(source), entry.phase, ticks, stop)
        if plan is None or entry.generation + plan.offset > min(
            _LITERAL_CAP, max_steps
        ):
            return None
        # Eight bits per packed cell, including physical leading zero room.
        if 8 * plan.width > max_state_bits:
            return None
        literal, clipped = _work(len(source), entry.phase, plan)
        if admission + literal + clipped > _CELL_CAP:
            return None
        # Reserve the portable peak as well as the native buffers. Tuple
        # cells and the two directional passes may coexist during clipping.
        scratch.reserve(nodes=128 + 6 * plan.width)
        native = _native()
        result = (
            _portable(source, plan, stop)
            if native is None
            else native(
                bytes(source),
                plan.offset,
                plan.width,
                plan.phase,
                plan.halo,
                plan.pairs,
                stop,
                _CELL_CAP - admission,
            )
        )
        cells, front, suffix = result
        if front != literal or suffix != clipped or len(cells) != 4:
            raise ArithmeticError(
                "C0 aperture did not satisfy its admitted work and extent"
            )
        lower, upper = four_tick_source_responses(
            (cells[0], cells[1], cells[2], cells[3])
        )
        if lower != upper:
            return None
        return C0PointedAperture(
            lower,
            _width(len(source), entry.phase, ticks + 4),
            plan.phase,
            (entry.phase + ticks + 4) % 4,
            entry.generation + plan.offset,
            plan.pairs + 2,
            admission + front,
            suffix,
            native is not None,
        )
