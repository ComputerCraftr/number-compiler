"""One source-bound physical wake pair over an acquired finite interval."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import arithmetic_automata as keys
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
)

from .padded_edge import (
    FIVE_PADDED_EDGE,
    FIVE_PADDED_EDGE_PHASES,
    FIVE_PADDED_LOW_SUFFIX,
    FIVE_PADDED_MOVER,
    FivePairedStage,
    five_high_face_trim,
    five_padded_origin,
    five_stage_port,
    join_five_stage_ports,
    verify_padded_edge,
)
from .prefix_guard import decimal_width, guard_from_source_parts

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSource, FiveReverseSourceAdapter


@dataclass(frozen=True, slots=True)
class FiveIndexedWakePair:
    """A finite pair interval bound to its original source and actual clocks.

    The source is the immutable initial issuer; an intermediate source clock
    identifies the issued local interval, not a materialized full endpoint.
    This record grants no authority to repeat beyond its target clock.
    """

    source: FiveReverseSource
    source_clock: int
    target_clock: int
    start: int
    source_width: int
    first_width: int
    terminal_width: int
    low_trim: int
    high_trim: int
    high_face: tuple[int, int, int, int]
    high_halo: tuple[int, ...]
    clearance: int
    inlet: tuple[int, int]
    outlet: tuple[int, int]
    stages: tuple[FivePairedStage, ...]


def issue_indexed_wake_pair(
    adapter: FiveReverseSourceAdapter,
    source: FiveReverseSource,
    start: int,
    count: int,
    scratch_owner: int,
) -> FiveIndexedWakePair | None:
    """Issue the demanded moving interval from the actual generation-zero seed."""
    return _issue_initial_pair(adapter, source, start, count, scratch_owner, 2, 4)


def _issue_initial_pair(
    adapter: FiveReverseSourceAdapter,
    source: FiveReverseSource,
    start: int,
    count: int,
    scratch_owner: int,
    through_clock: int,
    high_count: int,
) -> FiveIndexedWakePair | None:
    owner = adapter.term
    owner.check_open()
    adapter.validate_source(source)
    if type(start) is not int or start < 0 or type(count) is not int or count < 1:
        raise ValueError("invalid indexed wake demand")
    if owner.generation != through_clock or start < len(FIVE_PADDED_EDGE) + 2:
        return None
    issuer = source.issuer
    owner.require_prefix_issuer(issuer)
    # This bounds exact decimal-width determination, source interval powers,
    # extraction and the retained pair ports before any source arithmetic.
    width_bound = max(1, (source.seed.bit_length() * 30103 + 99999) // 100000)
    reservation = 8 * (width_bound + count + 16)
    try:
        with adapter.ledger.reservation(
            scratch_owner, entries=reservation, nodes=reservation
        ):
            seed = source.seed
            edge_width = len(FIVE_PADDED_EDGE)
            edge = seed % 10**edge_width
            adapter.ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, edge_width)
            if edge != FIVE_PADDED_LOW_SUFFIX:
                return None
            width = decimal_width(seed)
            if (
                width < high_count + 1
                or start + count > width - 1
                or (3322 * (width + through_clock) + 999) // 1000 > owner.max_state_bits
            ):
                return None
            # The low frontier is an odd run of 3s followed by an actual
            # ordered supplier. Never scan beyond the demanded input seam.
            tail = seed // 10**edge_width
            clearance = 0
            clearance_limit = start - edge_width - len(FIVE_PADDED_MOVER) - 2
            while clearance < clearance_limit:
                adapter.ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS)
                if tail % 10 != 3:
                    break
                tail //= 10
                clearance += 1
            if clearance < 3 or clearance % 2 == 0:
                return None
            supplier_value = int("".join(map(str, reversed(FIVE_PADDED_MOVER))))
            supplier = tail % 10 ** len(FIVE_PADDED_MOVER)
            adapter.ledger.bump(
                keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, len(FIVE_PADDED_MOVER)
            )
            if supplier != supplier_value:
                return None
            high_value = seed // 10 ** (width - high_count)
            high_halo = tuple(
                high_value // 10 ** (high_count - index - 1) % 10
                for index in range(high_count)
            )
            adapter.ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, high_count)
            high = high_value // 10 ** (high_count - 4)
            guard = guard_from_source_parts(width, 3, high, 0, 5)
            if (
                guard is None
                or guard.second_widths is None
                or guard.width_effect is None
            ):
                return None
            if len(set(guard.second_widths)) != 1 or guard.first_width != width + 1:
                return None
            terminal = guard.second_widths[0]
            high_trim = five_high_face_trim(high // 1000, (high // 100) % 10)
            if terminal != width + 2 - high_trim:
                raise ArithmeticError(
                    "indexed wake high width differs from source guard"
                )
            # Phase zero has no low crop. Only the actual requested interval
            # and its two incoming source digits are acquired.
            raw = seed // 10 ** (start - 2)
            digits: list[int] = []
            for _ in range(count + 2):
                raw, digit = divmod(raw, 10)
                digits.append(digit)
            adapter.ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, count + 2)
            stages = tuple(
                join_five_stage_ports(
                    five_stage_port(digits[i], digits[i + 1]),
                    five_stage_port(digits[i + 1], digits[i + 2]),
                )
                for i in range(count)
            )
            verify_padded_edge(adapter.ledger)
            adapter.ledger.bump(keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS, count)
            owner.require_prefix_issuer(issuer)
            adapter.validate_source(source)
            if owner.generation != through_clock:
                raise ValueError("indexed wake source clock changed")
            return FiveIndexedWakePair(
                source=source,
                source_clock=0,
                target_clock=2,
                start=start,
                source_width=width,
                first_width=width + 1,
                terminal_width=terminal,
                low_trim=0,
                high_trim=high_trim,
                high_face=(high // 1000, high // 100 % 10, high // 10 % 10, high % 10),
                high_halo=high_halo,
                clearance=clearance,
                inlet=(digits[0], digits[1]),
                outlet=(digits[-2], digits[-1]),
                stages=stages,
            )
    except BlockContextBudgetExceeded:
        return None


def issue_reblocked_wake_pair(
    adapter: FiveReverseSourceAdapter,
    source: FiveReverseSource,
    start: int,
    count: int,
    scratch_owner: int,
) -> FiveIndexedWakePair | None:
    """Compose the next physical pair from the first action's actual seams."""
    from .wake_reblocking import (
        advance_authenticated_high_face,
        require_consistent_width_guard,
    )

    owner = adapter.term
    owner.check_open()
    adapter.validate_source(source)
    if type(start) is not int or start < 1 or type(count) is not int or count < 1:
        raise ValueError("invalid reblocked wake demand")
    if owner.generation != 4:
        return None
    # Translate the requested band through the actual next low crop; the
    # previous row must issue the two ordered inlet cells as well.
    phase = FIVE_PADDED_EDGE_PHASES[1]
    low_trim = next((i for i, digit in enumerate(phase) if digit), len(phase))
    crop = five_padded_origin(2) - five_padded_origin(1)
    if low_trim == len(phase) or low_trim != crop:
        raise ArithmeticError("reblocked wake low phase lost its physical crop")
    prior_start = start + crop - 2
    width_bound = max(1, (source.seed.bit_length() * 30103 + 99999) // 100000)
    reservation = 8 * (width_bound + count + 24)
    try:
        with adapter.ledger.reservation(
            scratch_owner, entries=reservation, nodes=reservation
        ):
            prior = _issue_initial_pair(
                adapter, source, prior_start, count + 2, scratch_owner, 4, 6
            )
            if prior is None or prior.clearance < 3:
                return None
            if (
                prior.source is not source
                or prior.source_clock != 0
                or prior.target_clock != 2
                or len(prior.high_halo) != 6
                or prior.high_halo[:4] != prior.high_face
            ):
                raise ValueError("reblocked wake source or high halo changed")
            first_high = 0
            for digit in prior.high_face:
                first_high = 10 * first_high + digit
            first_guard = guard_from_source_parts(
                prior.source_width, 3, first_high, 0, 5
            )
            if (
                first_guard is None
                or first_guard.second_widths is None
                or first_guard.width_effect is None
            ):
                return None
            if first_guard.second_widths != (prior.terminal_width,) * 5:
                raise ValueError("reblocked source width changed")
            high = advance_authenticated_high_face(
                first_guard,
                list(prior.high_halo),
                4,
                lambda: adapter.ledger.bump(FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS),
                expected_trim=prior.high_trim,
            )
            high_value = 0
            for digit in high:
                high_value = 10 * high_value + digit
            # Authenticate the actual next low phase and ordered high face
            # through the existing five-port width proof.
            guard = guard_from_source_parts(
                prior.terminal_width, 3, high_value, low_trim, phase[low_trim]
            )
            if (
                guard is None
                or guard.second_widths is None
                or guard.width_effect is None
            ):
                return None
            first_width = guard.first_width
            if first_width is None or len(set(guard.second_widths)) != 1:
                return None
            require_consistent_width_guard(
                guard,
                prior.terminal_width,
                prior.terminal_width - low_trim + int(phase[low_trim] >= 2),
            )
            terminal = guard.second_widths[0]
            high_trim = five_high_face_trim(high[0], high[1])
            if terminal != prior.terminal_width + 2 - low_trim - high_trim:
                raise ArithmeticError(
                    "reblocked wake high width differs from source guard"
                )
            if start + count > terminal - 1:
                return None
            values = tuple(stage.digit for stage in prior.stages)
            if len(values) != count + 2 or prior.start != prior_start:
                raise ValueError("reblocked wake demand or inlet changed")
            stages = tuple(
                join_five_stage_ports(
                    five_stage_port(values[i], values[i + 1]),
                    five_stage_port(values[i + 1], values[i + 2]),
                )
                for i in range(count)
            )
            adapter.ledger.bump(keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS, count)
            owner.require_prefix_issuer(source.issuer)
            adapter.validate_source(source)
            if owner.generation != 4:
                raise ValueError("reblocked wake source clock changed")
            return FiveIndexedWakePair(
                source=source,
                source_clock=2,
                target_clock=4,
                start=start,
                source_width=prior.terminal_width,
                first_width=first_width,
                terminal_width=terminal,
                low_trim=low_trim,
                high_trim=high_trim,
                high_face=(high[0], high[1], high[2], high[3]),
                high_halo=tuple(high),
                clearance=prior.clearance - 2,
                inlet=(values[0], values[1]),
                outlet=(values[-2], values[-1]),
                stages=stages,
            )
    except BlockContextBudgetExceeded:
        return None
