"""Source-qualified clock reads and their exact portable fallback."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from os import environ

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.comma.arithmetic import cycle_transfer
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SourceStopObservation,
)
from number_compiler.sequences.comma.source_sector_candidate import PhysicalFragment


@dataclass(frozen=True, slots=True)
class ClockRead:
    value: int
    cycles: int
    prefix: int
    seams: int
    represented: int
    stop: tuple[int, int, int, int, int, int, int]
    contracted: bool


def _stop_fields(
    stop: SourceStopObservation,
) -> tuple[int, int, int, int, int, int, int]:
    if type(stop) is not SourceStopObservation:
        raise PermissionError("source-cycle clock returned a foreign stop")
    return (
        stop.source,
        stop.terminal,
        stop.duration,
        stop.cut_offset,
        stop.elapsed_decades,
        stop.stop_exponent,
        stop.fork_digit,
    )


def try_crt_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead | None:
    """Consume the published source receipt, releasing only a new failed one."""
    from number_compiler.sequences.comma.crt_clock_observation import (
        CRTClockObservation,
    )
    from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

    with lease.checked_index() as source:
        prior = source.existing_weighted_clock()
        try:
            clock = source.weighted_clock(work, bits, contracted_only=True)
        except BlockContextBudgetExceeded:
            return None
        if type(clock) is not CRTWeightedClock:
            return None
        if source.require_weighted_clock() is not clock:
            raise PermissionError("CRT clock observation has a foreign source")
        try:
            observed = clock.clock_at(source, index, work, bits)
        except BlockContextBudgetExceeded:
            if prior is None:
                source.retire_provisional_clock(clock)
            return None
        if type(observed) is not CRTClockObservation:
            raise PermissionError("CRT clock returned a foreign observation")
        stop = _stop_fields(observed.stop)
        fields = (
            observed.value,
            observed.cycles,
            observed.prefix,
            observed.seams,
            observed.represented,
            *stop,
        )
        if any(type(value) is not int or value < 0 for value in fields):
            raise PermissionError("CRT clock returned malformed observation fields")
        if observed.represented != index - 1 or stop[3] > stop[2]:
            raise PermissionError("CRT clock returned an inconsistent cut")
        if source.require_weighted_clock() is not clock:
            raise PermissionError("CRT source changed during clock observation")
        lease.require_active()
        return ClockRead(
            observed.value,
            observed.cycles,
            observed.prefix,
            observed.seams,
            observed.represented,
            stop,
            True,
        )


def read_legacy_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead:
    """Read the exact writer grouping from the existing source visitor."""
    cycles = prefix = seams = represented = 0
    stop: tuple[int, int, int, int, int, int, int] | None = None

    def visit(fragment: PhysicalFragment | None, steps: int) -> None:
        nonlocal cycles, prefix, seams, represented
        work(1)
        bits(steps.bit_length() + 8)
        represented += steps
        if fragment is None or fragment.strict_increment is not None:
            seams += steps
        else:
            transfer = cycle_transfer(fragment.leading, fragment.source % 10)
            whole, residual = divmod(steps, transfer.period)
            cycles += whole
            prefix += residual

    def observe_stop(observation: SourceStopObservation) -> None:
        nonlocal stop
        stop = _stop_fields(observation)
        work(1)
        bits(sum(part.bit_length() for part in stop))

    value = lease.nth(
        index - 1,
        charge_work=work,
        charge_bits=bits,
        visit=visit,
        observe_stop=observe_stop,
    )
    if represented != index - 1 or stop is None:
        raise ArithmeticError(
            "weighted clock lost represented transitions or first stop"
        )
    return ClockRead(value, cycles, prefix, seams, represented, stop, False)


def initial_clock_eligible(index: int) -> bool:
    """Keep explicit powered and legacy routing overrides."""
    if "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX" in environ:
        return False
    from number_compiler.sequences.comma.source_initial_action import (
        INITIAL_STOP_OFFSET,
    )
    from number_compiler.sequences.comma.weighted_index_locator import ORIGIN_INDEX

    return 0 <= index - ORIGIN_INDEX <= INITIAL_STOP_OFFSET


def try_first_receiving_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead | None:
    """Read a bounded first receiving-round clock when the default admits it."""
    from number_compiler.sequences.comma.source_initial_action import (
        FIRST_POST_FORK_INDEX,
        INITIAL_STOP_OFFSET,
    )

    if not 0 <= index - FIRST_POST_FORK_INDEX <= INITIAL_STOP_OFFSET:
        return None
    from number_compiler.sequences.comma.source_initial_clock import (
        first_post_fork_clock,
    )

    return first_post_fork_clock(lease, index, work, bits)


def read_unpowered_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead:
    if initial_clock_eligible(index):
        from number_compiler.sequences.comma.source_initial_clock import (
            read_initial_clock,
        )

        try:
            return read_initial_clock(lease, index, work, bits)
        except BlockContextBudgetExceeded:
            # A temporary guard workspace may not fit a caller's budget.
            pass
    return read_legacy_clock(lease, index, work, bits)
