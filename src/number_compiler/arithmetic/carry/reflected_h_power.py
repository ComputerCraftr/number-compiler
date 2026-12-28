"""Source-bounded reflected multiplication using padded H cones."""

from __future__ import annotations

import os
from collections.abc import Callable, Generator
from contextlib import ExitStack, closing, contextmanager, nullcontext
from dataclasses import dataclass
from itertools import count
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.automata.slp_walks import iter_symbols, symbol_at
from number_compiler.arithmetic.automata.temporal_cone import (
    CarrySpacetimePower,
    TemporalSquareScratchReservation,
)
from number_compiler.arithmetic.carry.decimal_slp_action import multiply_decimal_slp
from number_compiler.arithmetic.carry.reflected_h_periodic import (
    automatic_five_periodic_requested,
    padded_h_workload,
    periodic_cell_parts,
    periodic_kernels,
    periodic_rotor_kernel,
)
from number_compiler.arithmetic.carry.reflected_h_periodic import (
    measured_five_ring_default as _measured_five_ring_default,
)
from number_compiler.arithmetic.carry.reflected_h_prefilter import may_have_small_period
from number_compiler.arithmetic.carry.reflected_h_rotor_metrics import (
    retire_padded_h_power,
)
from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
    adjacent_cell_summary,
    cell_slp_interval,
    exact_periodic_cell_source,
    normalize_reflected_cell_slp,
    single_cell_slp_emit,
    slp_zero_edges,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import (
    digits_lsd,
    reverse_decimal_and_width,
)
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys

if TYPE_CHECKING:
    from .padded_h_port_events import PaddedHFinalPortDemand, PaddedHFirstPortDemand

_CELL_ARENA_SERIAL = count()
_PERIODIC_PLAN_ISSUER = object()


@dataclass(slots=True)
class _PeriodicPlanLease:
    active: bool = True
    used: bool = False


@dataclass(frozen=True, slots=True)
class PeriodicPhysicalPlan:
    """A leased inlet and geometry, scoped to one live source request."""

    seed: int
    generation: int
    multiplier: int
    max_state_bits: int
    ledger: ResourceLedger
    owner: int
    cells: tuple[int, ...]
    horizon: int
    parts: tuple[int, int, int]
    source_identity: object | None
    max_steps: int | None
    lease: _PeriodicPlanLease
    issuer: object
    binding: tuple[object, ...]

    def validate(
        self,
        seed: int,
        generation: int,
        multiplier: int,
        max_state_bits: int,
        ledger: ResourceLedger,
        owner: int,
        source_identity: object | None = None,
        max_steps: int | None = None,
    ) -> None:
        issued = _ACTIVE_PERIODIC_PLANS.get(id(self))
        expected = (
            self.seed,
            self.generation,
            self.multiplier,
            self.max_state_bits,
            self.ledger,
            self.owner,
            self.cells,
            self.horizon,
            self.parts,
            self.source_identity,
            self.max_steps,
            self.lease,
            ledger.max_nodes,
            ledger.max_cache_entries,
        )
        if (
            not self.lease.active
            or self.lease.used
            or issued is None
            or issued[0] is not self
            or issued[1] is not self.binding
            or self.issuer is not _PERIODIC_PLAN_ISSUER
            or self.binding != expected
            or self.binding[4] is not self.ledger
            or self.binding[6] is not self.cells
            or self.binding[8] is not self.parts
            or self.binding[9] is not self.source_identity
            or self.binding[11] is not self.lease
            or (self.seed, self.generation, self.multiplier, self.max_state_bits)
            != (seed, generation, multiplier, max_state_bits)
            or self.ledger is not ledger
            or self.owner != owner
            or self.source_identity is not source_identity
            or self.max_steps != max_steps
        ):
            raise ValueError("periodic physical plan binding changed")


_ACTIVE_PERIODIC_PLANS: dict[int, tuple[PeriodicPhysicalPlan, tuple[object, ...]]] = {}


def _observed_periodic_cell_parts(
    cells: tuple[int, ...], ledger: ResourceLedger
) -> tuple[int, int, int] | None:
    """Count actual source comparisons only when the experiment is requested."""
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR") != "1":
        return periodic_cell_parts(cells)
    comparisons: list[int] = []
    result = periodic_cell_parts(cells, comparisons=comparisons)
    ledger.bump(carry_keys.REFLECTED_H_ROTOR_INLET_CELLS, len(cells))
    ledger.bump(carry_keys.REFLECTED_H_ROTOR_PERIOD_COMPARISONS, comparisons[0])
    return result


@contextmanager
def native_periodic_source_plan(
    seed: int,
    steps: int,
    multiplier: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    owner: int,
    *,
    source_identity: object | None = None,
    max_steps: int | None = None,
) -> Generator[PeriodicPhysicalPlan | None, None, None]:
    """Lease the checked inlet through the selected source action."""
    if (source_identity is None) != (max_steps is None) or (
        max_steps is not None and (type(max_steps) is not int or steps > max_steps)
    ):
        raise ValueError("invalid periodic source authority or step budget")
    if (
        not padded_h_workload(seed, steps, max_state_bits)
        or steps > 2049
        or ledger.max_nodes is not None
        or ledger.max_cache_entries is not None
    ):
        yield None
        return
    auto = _measured_five_ring_default(seed, steps, multiplier)
    if automatic_five_periodic_requested(multiplier, auto=auto) and not (
        may_have_small_period(seed, steps)
    ):
        yield None
        return
    width = (seed.bit_length() * 30103 + 99999) // 100000 + 1
    # A nonempty periodic interior must remain after the causal seam.
    if width <= steps:
        yield None
        return
    # Resolve the optional native module only after the measured source
    # prefilter and geometry have admitted this funded request.
    if periodic_kernels(multiplier, auto=auto) is None:
        yield None
        return
    with ExitStack() as stack:
        try:
            stack.enter_context(
                ledger.reservation(
                    owner, entries=4 * (width + 4), nodes=4 * (width + 4)
                )
            )
            cells, horizon = _admit_padded_h_inlet(
                seed, steps, multiplier, max_state_bits
            )
            parts = _observed_periodic_cell_parts(cells, ledger)
        except BlockContextBudgetExceeded:
            yield None
            return
        if parts is None or len(cells) - parts[0] - parts[1] <= horizon:
            yield None
            return
        lease = _PeriodicPlanLease()
        binding = (
            seed,
            steps,
            multiplier,
            max_state_bits,
            ledger,
            owner,
            cells,
            horizon,
            parts,
            source_identity,
            max_steps,
            lease,
            ledger.max_nodes,
            ledger.max_cache_entries,
        )
        plan = PeriodicPhysicalPlan(
            seed,
            steps,
            multiplier,
            max_state_bits,
            ledger,
            owner,
            cells,
            horizon,
            parts,
            source_identity,
            max_steps,
            lease,
            _PERIODIC_PLAN_ISSUER,
            binding,
        )
        ledger.bump(carry_keys.REFLECTED_H_PERIODIC_PLAN_PREPARATIONS)
        _ACTIVE_PERIODIC_PLANS[id(plan)] = (plan, binding)
        try:
            yield plan
        finally:
            del _ACTIVE_PERIODIC_PLANS[id(plan)]
            lease.active = False


def native_periodic_source_enabled(
    seed: int,
    steps: int,
    multiplier: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    owner: int,
) -> bool:
    """Check the finite source and conservative halo before constructing an SLP."""
    with native_periodic_source_plan(
        seed, steps, multiplier, max_state_bits, ledger, owner
    ) as plan:
        return plan is not None


def padded_h_cell(previous: int, current: int, multiplier: int) -> int:
    from .padded_h_port_events import h_stages

    divisor = 10 // multiplier
    before, first, second = h_stages(previous, current, multiplier)
    return (
        first // divisor
        + multiplier * (before % divisor)
        + 10 * (second // divisor + multiplier * (first % divisor))
    )


def padded_h_kernel(multiplier: int) -> Callable[[int, int], int]:
    """Compile the finite cell law from its two independent predecessor ports."""
    if type(multiplier) is not int or multiplier not in (2, 5):
        raise ValueError("reflected multiplier must be 2 or 5")
    divisor = 10 // multiplier
    incoming = bytes(previous // 10 // divisor for previous in range(100))
    offset = bytes(
        multiplier
        * (
            (multiplier * (previous // 10 % divisor) + previous % 10 // divisor)
            % divisor
        )
        for previous in range(100)
    )
    cells = bytearray()
    for current in range(100):
        low, high = current % 10, current // 10
        start = multiplier * (low % divisor)
        end = 10 * ((multiplier * (high % divisor) + low // divisor) // divisor)
        for carry in range(multiplier):
            first = start + carry
            cells.append(first // divisor + 10 * multiplier * (first % divisor) + end)
    contributions = bytes(cells)

    def transition(previous: int, current: int) -> int:
        return (
            offset[previous] + contributions[multiplier * current + incoming[previous]]
        )

    return transition


def normalize_h_cells(source: tuple[int, ...]) -> tuple[int, ...]:
    end = len(source)
    while end and source[end - 1] == 0:
        end -= 1
    if not end:
        return (0,)
    start = 0
    while source[start] == 0:
        start += 1
    if source[start] % 10:
        return source[start:end]
    # Dropping one low digit brings the next cell's low digit into this cell.
    # A last one-digit cell moves wholly into the preceding result.
    stop = end - int(source[end - 1] < 10)
    return tuple(
        source[i] // 10 + (10 * (source[i + 1] % 10) if i + 1 < end else 0)
        for i in range(start, stop)
    )


def decimal_slp_from_cells(
    cells: LedgerSLPArena,
    root: int,
    multiplier: int,
    output: LedgerSLPArena,
    owner: int,
    *,
    even: bool,
) -> int:
    """Publish decimal digits and carry seams in one source-DAG fold."""
    if type(multiplier) is not int or multiplier not in (2, 5):
        raise ValueError("reflected multiplier must be 2 or 5")
    divisor = 100 // multiplier

    def two_digits(cell: int) -> int:
        return output.word((cell // 10, cell % 10))

    summary = adjacent_cell_summary(
        cells,
        root,
        lambda left, right: two_digits(multiplier * right % 100 + left // divisor),
        output,
        output.ledger,
        owner,
        reverse_output=True,
    )
    if summary.first is None or summary.last is None:
        return output.terminal(0)
    decimal = output.concat(
        summary.internal, two_digits(multiplier * summary.first % 100)
    )
    carry = summary.last // divisor
    if carry:
        decimal = output.concat(output.terminal(carry), decimal)
    if not even:
        if symbol_at(output, decimal, 0) == 0:
            decimal = cell_slp_interval(
                output, decimal, 1, output.nodes[decimal].length
            )
        return decimal
    # The physical even endpoint is 2*reverse10(N(2*odd_track)). The
    # normalization is applied before this final multiplication, preserving
    # real trailing zeros such as 50 -> 10 on the physical odd track.
    decimal_width = output.nodes[decimal].length
    leading_zeros, trailing_zeros = slp_zero_edges(
        output, decimal, output.ledger, owner
    )
    if leading_zeros == decimal_width:
        return output.terminal(0)
    end = decimal_width - trailing_zeros
    if leading_zeros or end != decimal_width:
        decimal = cell_slp_interval(output, decimal, leading_zeros, end)
    action = multiply_decimal_slp(output, decimal, multiplier, output.ledger, owner)
    multiplied, final_carry = action.resolve(output, 0)
    if final_carry:
        multiplied = output.concat(multiplied, output.terminal(final_carry))
    with LedgerReservation(output.ledger, owner) as reserve:

        def reserve_slot(_node: int) -> None:
            reserve.reserve(entries=1, nodes=1)

        def release_slot(_node: int) -> None:
            reserve.release(entries=1, nodes=1)

        rows = fold_slp_dag(
            output,
            multiplied,
            empty_value=output.empty_id,
            terminal_value=output.terminal,
            concatenate=lambda left, right: output.concat(right, left),
            repeat=output.repeat,
            on_schedule=reserve_slot,
            on_unschedule=release_slot,
            on_evaluate=reserve_slot,
        )
        try:
            return rows[multiplied]
        finally:
            rows.clear()


def _padded_h_inlet(
    digits: tuple[int, ...], generation: int, multiplier: int
) -> tuple[tuple[int, ...], int]:
    """One physical odd/even inlet authority for both exact H executors."""
    if multiplier == 5 and generation % 2 == 0:
        previous = 0
        inlet: list[int] = []
        for digit in digits:
            inlet.append(digit // 2 + 5 * (previous % 2))
            previous = digit
        inlet.append(5 * (previous % 2))
        source = tuple(
            inlet[i] + (10 * inlet[i + 1] if i + 1 < len(inlet) else 0)
            for i in range(0, len(inlet), 2)
        )
        return source, generation // 2 - 1
    # The 2rev10 even projection reads the same odd track backwards.
    source = tuple(
        digits[-1 - i] + (10 * digits[-2 - i] if i + 1 < len(digits) else 0)
        for i in range(0, len(digits), 2)
    )
    return source, ((generation - 1) // 2 if generation % 2 else generation // 2 - 1)


def _admit_padded_h_inlet(
    seed: int, generation: int, multiplier: int, max_state_bits: int
) -> tuple[tuple[int, ...], int]:
    # Use the interpreter's fast conversion only within its configured limit.
    # The balanced radix fallback also accepts larger exact sources.
    try:
        digits = tuple(byte - 48 for byte in reversed(str(seed).encode("ascii")))
    except ValueError:
        digits = digits_lsd(seed, 10)
    bound_bits = (3322 * (len(digits) + generation + 1) + 999) // 1000
    if bound_bits > max_state_bits:
        raise BlockContextBudgetExceeded("padded cone exceeds proved width envelope")
    return _padded_h_inlet(digits, generation, multiplier)


def padded_h_execute_slp(
    seed: int,
    generation: int,
    multiplier: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_state_bits: int,
    emit: Callable[[LedgerSLPArena, int, bool], int],
    port_demand: PaddedHFirstPortDemand | PaddedHFinalPortDemand | None = None,
    on_issued_ports: Callable[[tuple[int, int, int, int], LedgerSLPArena, int], None]
    | None = None,
    _port_fallback: bool = False,
    _periodic_plan: PeriodicPhysicalPlan | None = None,
    _plan_source_identity: object | None = None,
    _plan_max_steps: int | None = None,
) -> int:
    """Execute selected dyadic H powers through a *single* cell-SLP arena.

    An ordered-port receiver runs only for the exact issued query, while the
    retained predecessor is live. It owns any additional readout work. The
    diagnostic demand's root by itself is not a source-issued receipt.
    """
    if (
        type(seed) is not int
        or seed < 0
        or type(generation) is not int
        or generation < 0
        or type(multiplier) is not int
        or multiplier not in (2, 5)
        or type(max_state_bits) is not int
        or max_state_bits < 1
    ):
        raise ValueError("invalid reflected source, generation or budget")
    if _periodic_plan is not None:
        if type(_periodic_plan) is not PeriodicPhysicalPlan:
            raise ValueError("invalid periodic physical plan")
        _periodic_plan.validate(
            seed,
            generation,
            multiplier,
            max_state_bits,
            ledger,
            scratch_owner,
            _plan_source_identity,
            _plan_max_steps,
        )
    if seed.bit_length() > max_state_bits:
        raise BlockContextBudgetExceeded("reflected source exceeds state-bit budget")
    if on_issued_ports is not None and (
        port_demand is None or not callable(on_issued_ports)
    ):
        raise ValueError("ordered H receiver requires a typed port demand")
    if type(_port_fallback) is not bool or (
        _port_fallback and (port_demand is None or on_issued_ports is None)
    ):
        raise ValueError("ordered H fallback requires an issued port receiver")
    is_final_port = False
    if port_demand is not None:
        from .padded_h_port_events import PaddedHFinalPortDemand, PaddedHFirstPortDemand

        if type(port_demand) not in (PaddedHFirstPortDemand, PaddedHFinalPortDemand):
            raise TypeError("ordered H ports require a typed demand")
        port_demand.preflight(ledger, scratch_owner)
        is_final_port = type(port_demand) is PaddedHFinalPortDemand
        if (
            seed == 0
            or generation < 3
            or (
                type(port_demand) is PaddedHFirstPortDemand and generation not in (3, 4)
            )
        ):
            raise ValueError("ordered H ports currently require exactly one H step")
    width_bound = (seed.bit_length() * 30103 + 99999) // 100000 + 1
    if seed == 0 or generation == 0:
        return _padded_h_execute(
            seed,
            generation,
            multiplier,
            ledger=ledger,
            scratch_owner=scratch_owner,
            max_state_bits=max_state_bits,
            emit=lambda items, even: single_cell_slp_emit(
                items, even, ledger, scratch_owner, emit, next(_CELL_ARENA_SERIAL)
            ),
        )
    reservation_scope = (
        ledger.reservation(
            scratch_owner,
            entries=4 * (width_bound + 4),
            nodes=4 * (width_bound + 4),
        )
        if _periodic_plan is None
        else nullcontext()
    )
    with reservation_scope:
        if _periodic_plan is None:
            source, steps = _admit_padded_h_inlet(
                seed, generation, multiplier, max_state_bits
            )
        else:
            source, steps = _periodic_plan.cells, _periodic_plan.horizon
            _periodic_plan.lease.used = True
            ledger.bump(carry_keys.REFLECTED_H_PERIODIC_PLAN_REUSES)
        if port_demand is not None and steps < 1:
            raise ValueError("ordered H ports require a physical H step")
        cell_arena = LedgerSLPArena(
            ledger, f"reflected-h-cell-{next(_CELL_ARENA_SERIAL)}", "reflected_h"
        )
        reservation = LedgerReservation(ledger, scratch_owner)
        transitions = 0
        kernel = padded_h_kernel(multiplier)

        def transition(a: int, b: int) -> int:
            nonlocal transitions
            transitions += 1
            return kernel(a, b)

        try:
            cell_root = normalize_reflected_cell_slp(
                cell_arena,
                exact_periodic_cell_source(
                    cell_arena,
                    source,
                    _periodic_plan.parts
                    if _periodic_plan is not None
                    else _observed_periodic_cell_parts(source, ledger),
                ),
                ledger,
                scratch_owner,
            )
            source_root = cell_root
            predecessor_root = source_root
            port_declined = False
            with TemporalSquareScratchReservation(reservation) as scratch:
                kernels = periodic_kernels(
                    multiplier,
                    auto=_measured_five_ring_default(seed, generation, multiplier),
                )
                bank = CarrySpacetimePower(
                    scratch,
                    None,
                    None,
                    cell_action=transition,
                    ring_batch=kernels[0] if kernels else None,
                    ring_edges=kernels[1] if kernels else None,
                    ring_rotor=(
                        periodic_rotor_kernel(multiplier)
                        if kernels and steps > 0 and steps & (steps - 1) == 0
                        else None
                    ),
                )
                try:
                    for bit in range(steps.bit_length() - 1, -1, -1):
                        if steps & (1 << bit):
                            span = 1 << bit
                            if is_final_port and steps & (span - 1) == 0:
                                endpoint, predecessor_root = (
                                    bank.advance_blocks_slp_with_predecessor(
                                        cell_arena, cell_root, span
                                    )
                                )
                                from .padded_h_port_events import (
                                    UnalignedHPredecessor,
                                    checked_h_predecessor,
                                )

                                try:
                                    predecessor_root = checked_h_predecessor(
                                        cell_arena,
                                        predecessor_root,
                                        ledger,
                                        scratch_owner,
                                    )
                                except (
                                    UnalignedHPredecessor,
                                    BlockContextBudgetExceeded,
                                ):
                                    if not _port_fallback:
                                        raise
                                    port_declined = True
                            else:
                                endpoint = bank.advance_blocks_slp(
                                    cell_arena, cell_root, span
                                )
                            cell_root = normalize_reflected_cell_slp(
                                cell_arena, endpoint, ledger, scratch_owner
                            )
                    result = (
                        0
                        if _port_fallback
                        else emit(
                            cell_arena,
                            cell_root,
                            multiplier == 2 and generation % 2 == 0,
                        )
                    )
                finally:
                    retire_padded_h_power(bank, ledger, transitions)
            if port_demand is not None and not port_declined:
                try:
                    port_demand.capture(
                        cell_arena, predecessor_root, multiplier, ledger, scratch_owner
                    )
                    if on_issued_ports is not None:
                        assert port_demand.root is not None
                        on_issued_ports(
                            (seed, generation, multiplier, max_state_bits),
                            port_demand.output,
                            port_demand.root,
                        )
                except BlockContextBudgetExceeded:
                    port_demand.rollback()
                    if not _port_fallback:
                        raise
                    port_declined = True
                except BaseException:
                    port_demand.rollback()
                    raise
            if port_declined:
                assert port_demand is not None
                port_demand.output.dispose()
                result = emit(
                    cell_arena, cell_root, multiplier == 2 and generation % 2 == 0
                )
            return result
        finally:
            try:
                cell_arena.dispose()
            except BaseException as error:
                if port_demand is not None:
                    try:
                        port_demand.rollback()
                    except BaseException as cleanup_error:
                        raise error from cleanup_error
                raise


_PACKED_H2_MIN_GENERATION: int | None = None


def _padded_h_execute(
    seed: int,
    generation: int,
    multiplier: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_state_bits: int,
    emit: Callable[[list[int], bool], int],
    publish_physical: Callable[[str], int] | None = None,
) -> int:
    """Compute a bounded physical endpoint via the same ledgered cone arena."""
    if (
        type(seed) is not int
        or seed < 0
        or type(generation) is not int
        or generation < 0
    ):
        raise ValueError("invalid reflected source or generation")
    if multiplier not in (2, 5) or type(multiplier) is not int:
        raise ValueError("reflected multiplier must be 2 or 5")
    if type(max_state_bits) is not int or max_state_bits < 1:
        raise ValueError("state-bit budget must be a positive integer")
    if seed.bit_length() > max_state_bits:
        raise BlockContextBudgetExceeded("reflected source exceeds state-bit budget")
    if (
        publish_physical is not None
        and multiplier == 2
        and padded_h_workload(seed, generation, max_state_bits)
    ):
        from number_compiler.kernels import native_reverse_enabled

        if native_reverse_enabled():
            from .native_reverse_actions import diagonal_endpoint

            root = diagonal_endpoint(
                ledger,
                scratch_owner,
                seed,
                multiplier,
                generation,
                max_state_bits,
                lambda digits, _work: publish_physical(digits),
            )
            if root is not None:
                return root
    width_bound = (seed.bit_length() * 30103 + 99999) // 100000 + 1
    if seed == 0 or generation == 0:
        with ledger.reservation(scratch_owner, nodes=2 * width_bound):
            cells = []
            value = seed
            while value:
                value, digit = divmod(value, 100)
                cells.append(digit)
            return emit(cells or [0], False)
    with ledger.reservation(
        scratch_owner,
        entries=4 * (width_bound + generation + 1),
        nodes=4 * (width_bound + generation + 1),
    ):
        source, steps = _admit_padded_h_inlet(
            seed, generation, multiplier, max_state_bits
        )
        if (
            multiplier == 2
            and seed.bit_length() >= 425
            and _PACKED_H2_MIN_GENERATION is not None
            and generation >= _PACKED_H2_MIN_GENERATION
            and ledger.max_nodes is None
            and ledger.max_cache_entries is None
        ):
            from number_compiler.arithmetic.carry.reflected_h_packed import (
                publish_packed_h2,
            )

            return publish_packed_h2(
                source,
                steps,
                generation % 2 == 0,
                ledger=ledger,
                scratch_owner=scratch_owner,
                emit=emit,
            )
        source = normalize_h_cells(source)
        reservation = LedgerReservation(ledger, scratch_owner)
        transitions = 0
        kernel: Callable[[int, int], int] | None = None

        def transition(left: int, right: int) -> int:
            nonlocal transitions
            transitions += 1
            return (
                padded_h_cell(left, right, multiplier)
                if kernel is None
                else kernel(left, right)
            )

        with TemporalSquareScratchReservation(reservation) as scratch:
            # Two 100-byte predecessor ports and two copies of at most
            # 500 bytes while freezing the contribution table.
            try:
                scratch.acquire(entries=4, nodes=320)
            except BlockContextBudgetExceeded:
                pass
            else:
                kernel = padded_h_kernel(multiplier)
            bank = CarrySpacetimePower(scratch, None, None, cell_action=transition)
            try:
                for bit in range(steps.bit_length() - 1, -1, -1):
                    if steps & (1 << bit):
                        source = normalize_h_cells(
                            bank.advance_blocks(source, 1 << bit)
                        )
                carry = 0
                output: list[int] = []
                for cell in source:
                    carry, digit = divmod(multiplier * cell + carry, 100)
                    output.append(digit)
                if carry:
                    output.append(carry)
                return emit(output, multiplier == 2 and generation % 2 == 0)
            finally:
                retire_padded_h_power(bank, ledger, transitions)


def padded_h_endpoint(
    seed: int,
    generation: int,
    multiplier: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_state_bits: int,
    use_slp_power: bool = False,
    _periodic_plan: PeriodicPhysicalPlan | None = None,
    _plan_source_identity: object | None = None,
    _plan_max_steps: int | None = None,
) -> int:
    """Compute a bounded physical endpoint via the ledgered cone arena."""

    # The H track is SLP-persistent across dyadic powers. Only the requested
    # final integer must be constructed; the intermediate rows are never
    # materialized into whole-base-100 tuples.
    if type(use_slp_power) is not bool:
        raise TypeError("SLP powering selector must be Boolean")
    if _periodic_plan is not None and not (use_slp_power and generation >= 128):
        raise ValueError("periodic plan requires its selected SLP route")
    if use_slp_power and generation >= 128:

        def emit_slp(cells: LedgerSLPArena, root: int, even: bool) -> int:
            if (
                multiplier == 5
                and ledger.max_nodes is None
                and ledger.max_cache_entries is None
                and cells.nodes[root].length >= 128
            ):
                from .reflected_h_integer import h_cell_integer

                return multiplier * h_cell_integer(
                    cells, root, scratch_owner, max_state_bits
                )
            number = 0
            with closing(
                iter_symbols(
                    cells,
                    root,
                    reverse=True,
                    ledger=ledger,
                    owner=scratch_owner,
                )
            ) as symbols:
                for digit in symbols:
                    number = number * 100 + digit
            number *= multiplier
            if even:
                reflected, _width = reverse_decimal_and_width(number)
                return multiplier * reflected
            return number

        return padded_h_execute_slp(
            seed,
            generation,
            multiplier,
            ledger=ledger,
            scratch_owner=scratch_owner,
            max_state_bits=max_state_bits,
            _periodic_plan=_periodic_plan,
            _plan_source_identity=_plan_source_identity,
            _plan_max_steps=_plan_max_steps,
            emit=emit_slp,
        )

    def emit(cells: list[int], even: bool) -> int:
        result = cells[-1]
        for i in range(len(cells) - 2, -1, -1):
            cell = cells[i]
            result = result * 100 + cell
        if even:
            reverse = 0
            while result:
                result, digit = divmod(result, 10)
                reverse = 10 * reverse + digit
            result = multiplier * reverse
        return result

    return _padded_h_execute(
        seed,
        generation,
        multiplier,
        ledger=ledger,
        scratch_owner=scratch_owner,
        max_state_bits=max_state_bits,
        emit=emit,
    )


def padded_h_publish(
    seed: int,
    generation: int,
    multiplier: int,
    *,
    arena: LedgerSLPArena,
    scratch_owner: int,
    max_state_bits: int,
    use_slp_power: bool = False,
    _periodic_plan: PeriodicPhysicalPlan | None = None,
    _plan_source_identity: object | None = None,
    _plan_max_steps: int | None = None,
) -> int:
    """Publish an exact MSD-first endpoint in the receiving SLP arena."""
    arena.empty()
    checkpoint = len(arena.nodes)
    if type(use_slp_power) is not bool:
        raise TypeError("SLP powering selector must be Boolean")
    if _periodic_plan is not None and not (use_slp_power and generation >= 128):
        raise ValueError("periodic plan requires its selected SLP route")
    # Explicit source-SLP consumers select the compressed intermediate path.
    if use_slp_power and generation >= 128:
        try:
            return padded_h_execute_slp(
                seed,
                generation,
                multiplier,
                ledger=arena.ledger,
                scratch_owner=scratch_owner,
                max_state_bits=max_state_bits,
                _periodic_plan=_periodic_plan,
                _plan_source_identity=_plan_source_identity,
                _plan_max_steps=_plan_max_steps,
                emit=lambda cells, root, even: decimal_slp_from_cells(
                    cells, root, multiplier, arena, scratch_owner, even=even
                ),
            )
        except BaseException as error:
            try:
                arena.rollback_unpublished_suffix(checkpoint)
            except BaseException as cleanup_error:
                raise error from cleanup_error
            raise

    def emit(cells: list[int], even: bool) -> int:
        top = cells[-1]
        digits = [top // 10, top % 10] if top >= 10 else [top]
        for i in range(len(cells) - 2, -1, -1):
            cell = cells[i]
            digits.extend((cell // 10, cell % 10))
        if not even:
            return arena.word(digits)
        while len(digits) > 1 and digits[-1] == 0:
            digits.pop()
        source = arena.word(digits)
        action = multiply_decimal_slp(
            arena, source, multiplier, arena.ledger, scratch_owner
        )
        output, carry = action.resolve(arena, 0)
        if carry:
            output = arena.concat(output, arena.terminal(carry))
        with arena.ledger.reservation(scratch_owner, nodes=4 * (len(arena.nodes) + 1)):
            rows = fold_slp_dag(
                arena,
                output,
                empty_value=arena.empty_id,
                terminal_value=arena.terminal,
                concatenate=lambda left, right: arena.concat(right, left),
                repeat=arena.repeat,
            )
            try:
                return rows[output]
            finally:
                rows.clear()

    try:
        return _padded_h_execute(
            seed,
            generation,
            multiplier,
            ledger=arena.ledger,
            scratch_owner=scratch_owner,
            max_state_bits=max_state_bits,
            emit=emit,
            publish_physical=lambda digits: arena.word(
                bytes(ord(d) - 48 for d in digits)
            ),
        )
    except BaseException as error:
        try:
            arena.rollback_unpublished_suffix(checkpoint)
        except BaseException as cleanup_error:
            raise error from cleanup_error
        raise
