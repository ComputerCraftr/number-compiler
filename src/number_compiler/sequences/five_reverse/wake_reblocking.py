"""Finite source-bound reblocking of the returned five-reversal wake edge."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING
from weakref import ReferenceType, ref

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
)

from .padded_edge import (
    FIVE_PADDED_EDGE,
    FIVE_PADDED_EDGE_PHASES,
    FIVE_PADDED_LOW_SUFFIX,
    five_high_face_trim,
    five_stage_port,
    join_five_stage_ports,
    verify_padded_edge,
)
from .padded_train import wake_remaining_clearance, wake_selection
from .ports import FiveBorderPort
from .prefix_guard import (
    PrefixGuardResult,
    decimal_width,
    guard_from_source_parts,
    prefix_width_effect,
)

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSourceAdapter
    from .term import FiveReverseTerm


def _reblocking_work(seed: int, endpoint: int) -> int:
    width_bound = (endpoint.bit_length() * 30103 + 99999) // 100000 + 1
    source_width_bound = (seed.bit_length() * 30103 + 99999) // 100000 + 1
    return (
        2 * (seed.bit_length() + endpoint.bit_length())
        + 2 * (source_width_bound + width_bound)
        + 2 * len(FIVE_PADDED_EDGE)
    )


@dataclass(frozen=True, slots=True, eq=False)
class FiveWakeReblockedTail:
    """One finite physical tail observation, not a future repeat authority."""

    _owner: ReferenceType[FiveReverseTerm] = field(repr=False)
    _issuer: ArenaToken = field(repr=False)
    ticks: int
    initial_width: int
    final_width: int
    cut: int
    offset: int
    frontier: tuple[int, int]
    length: int
    crop: int
    remaining_clearance: int
    initial_port: FiveBorderPort
    terminal_port: FiveBorderPort

    def binding(self) -> tuple[object, ...]:
        return (
            self.ticks,
            self.initial_width,
            self.final_width,
            self.cut,
            self.offset,
            self.frontier,
            self.length,
            self.crop,
            self.remaining_clearance,
            self.initial_port,
            self.terminal_port,
        )

    def require_owner(self, owner: FiveReverseTerm) -> None:
        if self._owner() is not owner:
            raise ValueError("wake reblocking belongs to another owner")
        owner.require_prefix_issuer(self._issuer)
        if owner.generation != self.ticks:
            raise ValueError("wake reblocking belongs to another physical clock")


def issue_wake_reblocked_tail(
    adapter: FiveReverseSourceAdapter, scratch_owner: int, max_work: int
) -> FiveWakeReblockedTail | None:
    """Verify the complete zero-extended edge relation at an admitted return."""
    max_work = require_integer(max_work, "reblocked comparison work", 0)
    if max_work == 0:
        raise BlockContextBudgetExceeded("reblocked comparison has no work budget")
    owner = adapter.term
    source = adapter.source
    owner.check_open()
    adapter.validate_source(source)
    ticks = owner.generation
    pairs, odd = divmod(ticks, 2)
    if odd or pairs == 0 or pairs % len(FIVE_PADDED_EDGE_PHASES):
        return None
    if not owner.has_cached_endpoint():
        return None
    wake = adapter.cached_wake(source, scratch_owner)
    if wake is None:
        return None
    wake.guard.validate(pairs, wake.clearance)
    endpoint = owner.materialize(max_bits=owner.max_state_bits)
    length = len(FIVE_PADDED_EDGE)
    work = _reblocking_work(source.seed, endpoint)
    if max_work < work:
        raise BlockContextBudgetExceeded(
            "reblocked comparison cannot fund source and width"
        )
    with owner.reserve_scratch(entries=work, nodes=4 * work):
        digits = wake.read(0, length, pairs, adapter.ledger, scratch_owner)
        if digits is None:
            return None
        if digits != tuple(FIVE_PADDED_EDGE):
            raise ArithmeticError("returned wake edge disagrees with its source phase")
        initial_port = owner.source_port(source.seed)
        terminal_port = owner.source_port(endpoint)
        initial_width = initial_port.decimal_width
        final_width = terminal_port.decimal_width
        if initial_width != wake.guard.source_width:
            raise ValueError("wake reblocking lost its issued source width")
        if min(initial_width, final_width) < length:
            raise ValueError("wake reblocking lost its physical width")
        scale = 10**length
        if (
            source.seed % scale != FIVE_PADDED_LOW_SUFFIX
            or endpoint % scale != FIVE_PADDED_LOW_SUFFIX
        ):
            raise ArithmeticError(
                "physical endpoint disagrees with its issued wake edge"
            )
        cut = final_width - length
        offset = initial_width - final_width
        adapter.validate_source(source)
        owner.require_prefix_issuer(source.issuer)
        if owner.generation != ticks:
            raise ValueError("wake reblocking lost its physical clock")
        if adapter.cached_wake(source, scratch_owner) is not wake:
            raise ValueError("wake reblocking lost its admitted source guard")
        wake.guard.validate(pairs, wake.clearance)
        return FiveWakeReblockedTail(
            ref(owner),
            source.issuer,
            ticks,
            initial_width,
            final_width,
            cut,
            offset,
            (digits[-1], digits[-2]),
            length,
            wake.guard.crop,
            wake_remaining_clearance(wake.clearance, pairs),
            initial_port,
            terminal_port,
        )


def _selected_reissued_wake_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    receipt: FiveWakeReblockedTail,
    horizon_pairs: int,
    max_work: int,
    *,
    include_following: bool,
) -> tuple[PrefixGuardResult, PrefixGuardResult | None] | None:
    """Use authenticated two-face halos for the next physical pair's width.

    The halo supports the requested finite horizon, but the returned width
    guard covers only the first pair and grants no repeated action.
    """
    if type(receipt) is not FiveWakeReblockedTail:
        raise TypeError("wake width needs its source-issued reblocked tail")
    horizon_pairs = require_integer(horizon_pairs, "wake halo horizon", 0)
    max_work = require_integer(max_work, "wake halo work", 0)
    owner = adapter.term
    receipt.require_owner(owner)
    if horizon_pairs < 3:
        return None
    current = issue_wake_reblocked_tail(adapter, scratch_owner, max_work)
    if current is None:
        return None
    if receipt.binding() != current.binding():
        raise ValueError("wake reblocked tail no longer matches its source")
    ticks = 2 * horizon_pairs
    if owner.max_steps - current.ticks < ticks:
        return None
    if (
        wake_selection(current.remaining_clearance, horizon_pairs).copies
        != horizon_pairs
    ):
        return None
    width = current.final_width
    halo = 3 + 2 * ticks
    if 2 * halo > width:
        return None
    if (3322 * (width + ticks) + 999) // 1000 > owner.max_state_bits:
        return None
    wake = adapter.cached_wake(adapter.source, scratch_owner)
    if wake is None or halo > wake.guard.output_limit:
        return None
    endpoint = owner.materialize(max_bits=owner.max_state_bits)
    work = (
        _reblocking_work(adapter.source.seed, endpoint)
        + 2 * endpoint.bit_length()
        + 4 * width
        + 4 * halo
        # Four joined stage pairs and the next five-carry prefix guard.
        + (48 if include_following else 0)
    )
    if max_work < work:
        raise BlockContextBudgetExceeded(
            "wake halo cannot fund source and face extraction"
        )
    with owner.reserve_scratch(entries=work, nodes=4 * work):
        low = wake.read(0, halo, current.ticks // 2, adapter.ledger, scratch_owner)
        if low is None:
            return None
        if low[: len(FIVE_PADDED_EDGE)] != tuple(FIVE_PADDED_EDGE):
            raise ValueError("wake halo lost its issued ordered low edge")
        if low[:3] != current.terminal_port.low_digits:
            raise ValueError("wake halo disagrees with its terminal low port")
        low_value = 0
        for digit in reversed(low):
            low_value = 10 * low_value + digit
        if endpoint % 10**halo != low_value:
            raise ValueError("wake halo disagrees with the actual physical source")
        high_value = endpoint // 10 ** (width - halo)
        high = [0] * halo
        try:
            for index in range(halo - 1, -1, -1):
                high_value, high[index] = divmod(high_value, 10)
            if high_value or tuple(high[:3]) != current.terminal_port.high_digits:
                raise ValueError("wake halo disagrees with its terminal high port")
            guards = guards_from_authenticated_faces(
                width, high, low, include_following
            )
            if guards is None:
                return None
        finally:
            high.clear()
        owner.require_prefix_issuer(adapter.source.issuer)
        if adapter.cached_wake(adapter.source, scratch_owner) is not wake:
            raise ValueError("wake halo lost its admitted source guard")
        return guards


def guards_from_authenticated_faces(
    width: int,
    high: list[int],
    low: tuple[int, ...],
    include_following: bool,
    on_join: Callable[[], None] | None = None,
) -> tuple[PrefixGuardResult, PrefixGuardResult | None] | None:
    high_four = 1000 * high[0] + 100 * high[1] + 10 * high[2] + high[3]
    first = guard_from_source_parts(width, 3, high_four, 0, low[0])
    if first is None or first.width_effect is None:
        return None
    require_consistent_width_guard(first, width, width + int(low[0] >= 2))
    following = (
        _following_pair_guard(first, high, on_join) if include_following else None
    )
    if include_following and following is None:
        return None
    return first, following


def require_consistent_width_guard(
    guard: PrefixGuardResult, source_width: int, expected_middle: int
) -> None:
    """Bind each published physical width and effect to the complete carry menu."""
    middle = guard.first_width
    terminal = guard.second_widths
    if (
        guard.source_width != source_width
        or guard.width != 3
        or type(middle) is not int
        or middle < 1
        or middle != expected_middle
        or type(terminal) is not tuple
        or len(terminal) != 5
        or type(guard.border_widths) is not tuple
        or len(guard.border_widths) != 5
        or any(type(value) is not int for value in guard.border_widths)
        or any(type(value) is not int or value < 1 for value in terminal)
        or len(set(terminal)) != 1
    ):
        raise ValueError("wake width guard has a conflicting physical menu")
    widths, expected = prefix_width_effect(source_width, middle, guard)
    if terminal != widths:
        raise ValueError("wake width guard has a conflicting physical menu")
    if guard.width_effect != expected:
        raise ValueError("wake width guard has an inconsistent physical effect")


def advance_authenticated_high_face(
    first: PrefixGuardResult,
    high: list[int],
    count: int,
    on_join: Callable[[], None] | None = None,
    *,
    expected_trim: int | None = None,
) -> list[int]:
    """Advance one ordered high face under its existing checked width guard."""
    trim = five_high_face_trim(high[0], high[1])
    if expected_trim is not None and trim != expected_trim:
        raise ValueError("compiled wake high trim changed")

    def at(index: int) -> int:
        return 0 if index < 0 else high[index]

    normalized: list[int] = []
    try:
        for index in range(count):
            i = index + trim
            if on_join is not None:
                on_join()
            left = five_stage_port(at(i), at(i - 1))
            right = five_stage_port(at(i - 1), at(i - 2))
            normalized.append(join_five_stage_ports(left, right).digit)
        if len(normalized) < 3 or normalized[0] == 0:
            raise ArithmeticError("normalized wake high face lost its leading digit")
        prefix = 100 * normalized[0] + 10 * normalized[1] + normalized[2]
        if prefix not in first.per_carry:
            raise ArithmeticError(
                "normalized wake high face disagrees with its width guard"
            )
        return normalized
    except BaseException:
        normalized.clear()
        raise


def _following_pair_guard(
    first: PrefixGuardResult, high: list[int], on_join: Callable[[], None] | None = None
) -> PrefixGuardResult | None:
    """Reblock one high face and consume it in the next phase's width guard."""
    if first.width_effect is None or first.second_widths is None:
        return None
    if len(set(first.second_widths)) != 1:
        return None
    normalized = advance_authenticated_high_face(first, high, 4, on_join)
    prefix = 100 * normalized[0] + 10 * normalized[1] + normalized[2]
    high_four = 10 * prefix + normalized[3]
    phase = FIVE_PADDED_EDGE_PHASES[1]
    zeros = 0
    while zeros < len(phase) and phase[zeros] == 0:
        zeros += 1
    if zeros == len(phase):
        raise ArithmeticError("next wake phase lost its physical inlet")
    following = guard_from_source_parts(
        first.second_widths[0], 3, high_four, zeros, phase[zeros]
    )
    if following is None or following.width_effect is None:
        return None
    next_width = first.second_widths[0]
    require_consistent_width_guard(
        following, next_width, next_width - zeros + int(phase[zeros] >= 2)
    )
    return following


def selected_reissued_wake_pair_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    receipt: FiveWakeReblockedTail,
    horizon_pairs: int,
    max_work: int,
) -> PrefixGuardResult | None:
    selected = _selected_reissued_wake_width(
        adapter,
        scratch_owner,
        receipt,
        horizon_pairs,
        max_work,
        include_following=False,
    )
    return None if selected is None else selected[0]


def selected_reissued_wake_two_pair_effect(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    receipt: FiveWakeReblockedTail,
    horizon_pairs: int,
    max_work: int,
) -> PrefixSafety | None:
    """Compose two source-bound pair effects without replaying the scalar source."""
    selected = _selected_reissued_wake_width(
        adapter, scratch_owner, receipt, horizon_pairs, max_work, include_following=True
    )
    if selected is None:
        return None
    first, following = selected
    if following is None:
        return None
    if first.width_effect is None or following.width_effect is None:
        raise ArithmeticError("wake width action lost its physical effect")
    return first.width_effect.then(following.width_effect)


def selected_reissued_wake_width_events(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    receipt: FiveWakeReblockedTail,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    horizon_pairs: int,
    max_work: int,
) -> SelectedWidth:
    """Select the next four physical events relative to the cached endpoint.

    The cached source admission occurred earlier. This request executes no
    physical steps and does not certify a repeat beyond the selected pairs.
    """
    if type(receipt) is not FiveWakeReblockedTail:
        raise TypeError("wake width needs its source-issued reblocked tail")
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("wake width needs its typed phase demand and channel")
    horizon_pairs = require_integer(horizon_pairs, "wake halo horizon", 0)
    max_work = require_integer(max_work, "wake halo work", 0)
    receipt.require_owner(adapter.term)
    if demand.empty:
        return SelectedWidth(0, 0)
    if demand.has_selection_at_or_after(4):
        return SelectedWidth(
            None, 0, reason="wake width event coverage ends after two pairs"
        )
    following_needed = demand.has_selection_at_or_after(2)
    selected = _selected_reissued_wake_width(
        adapter,
        scratch_owner,
        receipt,
        horizon_pairs,
        max_work,
        include_following=following_needed,
    )
    if selected is None:
        return SelectedWidth(None, 0, reason="wake width event guard was not admitted")
    first, following = selected
    return select_wake_width_guards(first, following, demand, channel)


def select_wake_width_guards(
    first: PrefixGuardResult,
    following: PrefixGuardResult | None,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
) -> SelectedWidth:
    following_needed = demand.has_selection_at_or_after(2)
    if (
        first.source_width is None
        or first.first_width is None
        or first.second_widths is None
    ):
        raise ArithmeticError("wake width action lost its first physical pair")
    widths: tuple[int, ...] = (
        first.source_width,
        first.first_width,
        first.second_widths[0],
    )
    if following_needed:
        if (
            following is None
            or following.first_width is None
            or following.second_widths is None
        ):
            raise ArithmeticError("wake width action lost its following physical pair")
        if following.source_width != widths[-1]:
            raise ArithmeticError("wake width action lost its chronological join")
        widths += (following.first_width, following.second_widths[0])
    value = sum(
        channel.select(widths[tick + 1] - widths[tick])
        for tick in range(len(widths) - 1)
        if demand.contains(tick)
    )
    return SelectedWidth(
        value % 9,
        0,
        physical_admission_digits=first.source_width,
        source_port_layers=4 if following_needed else 2,
    )


def selected_initial_wake_width_events(
    owner: FiveReverseTerm,
    issuer: ArenaToken,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
) -> SelectedWidth | None:
    """Select the same finite action directly from an admitted initial wake."""
    owner.require_prefix_issuer(issuer)
    if (
        owner.generation != 0
        or owner.max_steps < 6
        or demand.has_selection_at_or_after(4)
    ):
        return None
    source = owner.seed
    length = len(FIVE_PADDED_EDGE)
    if source % 10**length != FIVE_PADDED_LOW_SUFFIX:
        return None
    # The three-pair noncontact theorem needs 2*3+1 physically clear digits.
    clearance = 2 * 3 + 1
    marker = FIVE_PADDED_LOW_SUFFIX + ((10**clearance - 1) // 3) * 10**length
    if source % 10 ** (length + clearance) != marker:
        return None
    if wake_selection(clearance, 3).copies != 3:
        return None
    width_bound = (source.bit_length() * 30103 + 99999) // 100000 + 1
    halo = 3 + 2 * 6
    following_needed = demand.has_selection_at_or_after(2)
    work = 2 * source.bit_length() + 4 * width_bound + 4 * halo + 256
    with owner.reserve_scratch(entries=work, nodes=4 * work):
        width = decimal_width(source)
        if (
            2 * halo > width
            or (3322 * (width + 6) + 999) // 1000 > owner.max_state_bits
        ):
            return None
        low_value = source % 10**halo
        low: list[int] = []
        high_value = source // 10 ** (width - halo)
        high = [0] * halo
        try:
            for index in range(halo):
                low_value, digit = divmod(low_value, 10)
                low.append(digit)
                high_value, high[halo - 1 - index] = divmod(high_value, 10)
            if high_value or tuple(low[:length]) != tuple(FIVE_PADDED_EDGE):
                raise ValueError("initial wake lost its ordered physical faces")
            verify_padded_edge(owner.resource_ledger)
            guards = guards_from_authenticated_faces(
                width,
                high,
                tuple(low),
                following_needed,
                lambda: owner.resource_ledger.bump(
                    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS
                ),
            )
        finally:
            low.clear()
            high.clear()
        if guards is None:
            return None
        owner.require_prefix_issuer(issuer)
        return select_wake_width_guards(*guards, demand, channel)
