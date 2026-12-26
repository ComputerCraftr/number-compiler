"""Finite same-owner reissue of a five-reversal prefix guard."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING
from weakref import ReferenceType, ref

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.prefix_channels import (
    PhysicalPrefixClock,
    select_prefix_channels,
)
from number_compiler.hashlife.interfaces.border_macros import (
    BorderTemporalSpan,
    BorderTemporalUnit,
    require_exact_temporal_port_join,
)
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
    FIVE_REVERSE_PREFIX_WIDE_GUARD_DIGIT_BOUND,
)

from . import prefix_admission
from .ports import FiveSourceTransfer, source_residue45
from .prefix_guard import (
    PrefixGuardResult,
    decimal_width,
    guard_from_source_parts,
    source_prefix_after_two,
)

if TYPE_CHECKING:
    from .term import FiveReverseTerm


@dataclass(frozen=True, slots=True, eq=False)
class FivePrefixContinuation:
    """One exact two-tick transfer and a newly checked target guard.

    Both guards are one-shot observations; this receipt does not authorize a
    repeated action or retain its source owner.
    """

    _owner: ReferenceType[FiveReverseTerm] = field(repr=False)
    _issuer: ArenaToken = field(repr=False)
    initial: PrefixGuardResult
    target: int
    target_guard: PrefixGuardResult
    transfer: FiveSourceTransfer
    # Keep the exact issued integer by reference. Residue and faces alone
    # cannot distinguish an interior replacement that preserves both seams.
    _issued_target: int | None = field(default=None, init=False, repr=False)

    def has_issued_target(self) -> bool:
        """Reject replacement of the physical target without replaying the pair."""
        return self.target == self._issued_target

    def require_owner(self, owner: FiveReverseTerm) -> None:
        """Check issuer lifetime and identity without replaying the pair."""
        if self._owner() is not owner:
            raise ValueError("prefix continuation belongs to another owner")
        owner.require_prefix_issuer(self._issuer)

    def validate(self, owner: FiveReverseTerm) -> None:
        """Recheck the source, phase, exact target, guards and both port seams."""
        self.require_owner(owner)
        fresh = owner.admit_prefix_continuation(self.initial.width)
        if fresh is None or (
            self.initial,
            self.target,
            self.target_guard,
            self.transfer,
        ) != (fresh.initial, fresh.target, fresh.target_guard, fresh.transfer):
            raise ValueError("prefix continuation no longer matches its source")


def issue_prefix_continuation(
    owner: FiveReverseTerm, issuer: ArenaToken, width: int
) -> tuple[FivePrefixContinuation | None, int]:
    """Observe a guarded pair and recheck its target without authorizing repeats."""
    from .term import FiveReverseTerm

    if type(owner) is not FiveReverseTerm:
        raise TypeError("prefix continuation needs its exact family owner")
    owner.require_prefix_issuer(issuer)
    if owner.generation != 0:
        raise ValueError("prefix continuation requires the original source phase")
    initial = owner.source_prefix_after_two(width)
    if initial is None:
        return None, 0
    if owner.max_steps < 4:
        raise BlockContextBudgetExceeded(
            "prefix continuation exceeds the remaining step budget"
        )
    transfer, target = owner.source_transfer_with_target()
    owner.require_prefix_issuer(issuer)
    width_bound = max(1, (target.bit_length() * 30103 + 99999) // 100000)
    scratch = 4 * (width_bound + width + 2)
    with owner.reserve_scratch(entries=scratch, nodes=scratch):
        target_guard = source_prefix_after_two(
            target, width, max_state_bits=owner.max_state_bits
        )
    owner.require_prefix_issuer(issuer)
    if target_guard is None:
        return None, 2
    target_width = decimal_width(target)
    if target_width < width or (
        target // 10 ** (target_width - width) not in initial.per_carry
    ):
        raise ArithmeticError("physical target differs from the prefix menu")
    receipt = FivePrefixContinuation(
        ref(owner), issuer, initial, target, target_guard, transfer
    )
    object.__setattr__(receipt, "_issued_target", target)
    return receipt, 2


def _next_projected_guard(
    owner: FiveReverseTerm, receipt: FivePrefixContinuation
) -> tuple[PrefixGuardResult, int] | None:
    """Reissue a width guard and its exact low port without a next row."""
    from .ports import FiveBorderPort, advance_guarded_border

    target = receipt.target_guard
    port = receipt.transfer.terminal_port
    widths = target.second_widths
    if (
        type(port) is not FiveBorderPort
        or target.source_width is None
        or target.source_width != port.decimal_width
        or target.first_width is None
        or widths is None
        or len(set(widths)) != 1
        or target.source_width < 7
        or len(port.high_digits) != 3
        or len(port.low_digits) != 3
    ):
        return None
    following_width = widths[0]
    if (3322 * (following_width + 2) + 999) // 1000 > owner.max_state_bits:
        return None
    width_bound = max(1, (receipt.target.bit_length() * 30103 + 99999) // 100000)
    with owner.reserve_scratch(
        entries=4 * (width_bound + 6) + 256, nodes=4 * (width_bound + 6) + 256
    ):
        owner.resource_ledger.bump(
            FIVE_REVERSE_PREFIX_WIDE_GUARD_DIGIT_BOUND, width_bound
        )
        wide = source_prefix_after_two(
            receipt.target, 4, max_state_bits=owner.max_state_bits
        )
        if wide is None or wide.exact_prefix is None or wide.second_widths != widths:
            return None
        head = (
            100 * port.high_digits[0] + 10 * port.high_digits[1] + port.high_digits[2]
        )
        tail = port.low_digits[0] + 10 * port.low_digits[1] + 100 * port.low_digits[2]
        # The reversed leading digit determines whether the first output
        # ends in zero, independently of every possible interior inlet.
        if tail % 10 == 0 or port.high_digits[0] % 2 == 0:
            return None
        outcomes: set[tuple[int, int, int, int]] = set()
        try:
            middles: list[tuple[int, int, int]] = []
            for first_inlet in range(5):
                owner.resource_ledger.bump(FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS)
                middle = advance_guarded_border(head, tail, first_inlet)
                if middle[1] % 10 == 0:
                    return None
                middles.append(middle)
            for index, (middle_head, middle_tail, first_growth) in enumerate(middles):
                for second_inlet in range(5):
                    owner.resource_ledger.bump(FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS)
                    final_head, final_tail, second_growth = advance_guarded_border(
                        middle_head, middle_tail, second_inlet
                    )
                    outcomes.add((final_head, final_tail, first_growth, second_growth))
                # Both transitions grew and every observed inlet agrees.  The
                # remaining identical middle states have the same ordered action.
                if (
                    index == 0
                    and first_growth == 1
                    and all(middle == middles[0] for middle in middles)
                    and len(outcomes) == 1
                    and next(iter(outcomes))[3] == 1
                ):
                    break
        except ValueError:
            return None
        if len(outcomes) != 1:
            return None
        final_head, final_tail, first_growth, second_growth = next(iter(outcomes))
        if (
            final_head != wide.exact_prefix // 10
            or target.first_width != target.source_width + first_growth
            or following_width != target.first_width + second_growth
            or final_tail == 0
        ):
            return None
        low_port = final_tail
        trailing = 0
        while final_tail % 10 == 0:
            final_tail //= 10
            trailing += 1
        guard = guard_from_source_parts(
            following_width, 3, wide.exact_prefix, trailing, final_tail % 10
        )
        return None if guard is None else (guard, low_port)


def _one_zero_odd_head(low_port: int, source_width: int, first_width: int) -> bool:
    """Bound every carry using a source-issued low port after one zero strip."""
    if low_port <= 0 or low_port >= 1000 or low_port % 10 != 0 or low_port % 100 == 0:
        return False
    digits = low_port // 10 % 100
    prefix = 5 * (10 * (digits % 10) + digits // 10)
    scale = 100 if prefix >= 100 else 10
    if (
        prefix < scale
        or prefix + 4 >= 10 * scale
        or prefix // scale != (prefix + 4) // scale
        or prefix // scale % 2 != 1
        or first_width != source_width - 1 + int(scale == 100)
        or source_width < 5
        or (scale == 10 and source_width < 8)
    ):
        return False
    return True


def selected_continued_width(
    owner: FiveReverseTerm, demand: LucasPhaseDemand, channel: WidthChannel
) -> SelectedWidth:
    """Select up to eight widths from finite source-bound guarded pairs."""
    from .ports import FiveBorderPort

    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("continued width needs its typed phase demand")
    if demand.has_selection_at_or_after(8):
        return SelectedWidth(None, 0, reason="later width needs a closed source seam")
    needs_eighth = demand.has_selection_at_or_after(7)
    needs_seventh = demand.has_selection_at_or_after(6)
    needs_extra = demand.has_selection_at_or_after(4)
    horizon = 8 if needs_eighth else 7 if needs_seventh else 6 if needs_extra else 4
    if owner.max_steps < horizon:
        return SelectedWidth(None, 0, reason="continuation exceeds the step budget")
    receipt, admission_ticks = owner.prefix_continuation_attempt(3)
    if receipt is None:
        return SelectedWidth(
            None,
            admission_ticks,
            reason="later selected width needs a closed source seam",
        )
    initial = receipt.initial
    target = receipt.target_guard
    receipt.require_owner(owner)
    transfer = receipt.transfer
    if (
        transfer.source_index != 0
        or transfer.steps != 2
        or transfer.start_phase != source_residue45(owner.seed, 0)
        or transfer.terminal_phase != source_residue45(owner.seed, 2)
        or transfer.terminal_phase != receipt.target % 45
    ):
        raise ValueError("prefix continuation has a mismatched physical phase")
    trace = receipt.transfer.trace
    if len(trace) != 2:
        raise ArithmeticError("continuation lost its exact physical port trace")
    first_source, first_target = trace[0].source, trace[0].target
    second_source, second_target = trace[1].source, trace[1].target
    if (
        not isinstance(first_source, FiveBorderPort)
        or not isinstance(first_target, FiveBorderPort)
        or not isinstance(second_source, FiveBorderPort)
        or not isinstance(second_target, FiveBorderPort)
    ):
        raise ArithmeticError("continuation lost its exact physical port trace")
    if (
        first_source.decimal_width != initial.source_width
        or first_target.decimal_width != initial.first_width
        or second_source != first_target
        or second_target.decimal_width != target.source_width
    ):
        raise ArithmeticError(
            "continuation physical seams disagree with guarded widths"
        )
    if first_source != transfer.initial_port or second_target != transfer.terminal_port:
        raise ValueError("prefix continuation has a mismatched endpoint seam")
    phases = tuple(source_residue45(owner.seed, tick) for tick in range(3))
    if (
        first_source.residue45,
        first_target.residue45,
        second_source.residue45,
        second_target.residue45,
    ) != (phases[0], phases[1], phases[1], phases[2]):
        raise ValueError("prefix continuation has a mismatched physical phase")

    def span(offset: int, source_phase: int, endpoint_phase: int) -> BorderTemporalSpan:
        return BorderTemporalSpan(
            family=FamilyId.FIVE_REVERSE,
            owner=owner,
            unit=BorderTemporalUnit.PHYSICAL_TICKS,
            radix=45,
            position=1,
            offset=offset,
            steps=1,
            duration_limit=owner.max_steps,
            clock_horizon=owner.max_steps,
            source_residue=source_phase,
            endpoint_residue=endpoint_phase,
        )

    require_exact_temporal_port_join(
        span(0, first_source.residue45, first_target.residue45),
        span(1, second_source.residue45, second_target.residue45),
    )
    if not receipt.has_issued_target():
        return SelectedWidth(None, 2, reason="continuation target differs from issue")
    projected_port = _next_projected_guard(owner, receipt) if needs_extra else None
    projected = None if projected_port is None else projected_port[0]
    if needs_extra and projected is None:
        return SelectedWidth(
            None, 2, reason="later selected width needs a closed source seam"
        )
    clearances = (
        initial.initial_nonoverlap_clearance,
        target.initial_nonoverlap_clearance,
    ) + (() if projected is None else (projected.initial_nonoverlap_clearance,))
    if any(clearance is None for clearance in clearances):
        return SelectedWidth(None, 2, reason="source clearance is not certified")
    checked_clearances = tuple(c for c in clearances if c is not None)
    selection = select_prefix_channels(
        tuple(
            prefix_admission.five_nonoverlap_channel(name, clearance)
            for name, clearance in zip(
                ("initial-nonoverlap", "target-nonoverlap", "projected-nonoverlap")[
                    : len(checked_clearances)
                ],
                checked_clearances,
                strict=True,
            )
        ),
        1,
    )
    if selection.copies != 1:
        return SelectedWidth(None, 2, reason="source clearance is not certified")
    PhysicalPrefixClock(selection, horizon, owner.max_steps)
    if (
        initial.source_width is None
        or initial.first_width is None
        or initial.second_widths is None
        or len(set(initial.second_widths)) != 1
        or target.source_width is None
        or target.first_width is None
        or target.second_widths is None
        or len(set(target.second_widths)) != 1
    ):
        return SelectedWidth(None, 2, reason="physical width menu is not singleton")
    if initial.second_widths[0] != target.source_width:
        raise ArithmeticError("continuation target width differs from its source guard")
    widths: tuple[int, ...] = (
        initial.source_width,
        initial.first_width,
        target.source_width,
        target.first_width,
        target.second_widths[0],
    )
    if projected is not None:
        if (
            projected.source_width != widths[-1]
            or projected.first_width is None
            or projected.second_widths is None
            or len(set(projected.second_widths)) != 1
        ):
            return SelectedWidth(None, 2, reason="physical width menu is not singleton")
        widths += (projected.first_width, projected.second_widths[0])
    if needs_seventh:
        if (
            projected is None
            or projected_port is None
            or projected.source_width is None
            or projected.first_width is None
        ):
            return SelectedWidth(
                None, 2, reason="later width needs a closed source seam"
            )
        interval = _one_zero_odd_head(
            projected_port[1], projected.source_width, projected.first_width
        )
        if (
            not interval
            or (3322 * (widths[-1] + 1) + 999) // 1000 > owner.max_state_bits
        ):
            return SelectedWidth(
                None, 2, reason="later width needs a closed source seam"
            )
        # The interval covers every exposed digit and inlet; the common odd
        # head makes the next physical product end in five.
        widths += (widths[-1] + 1,)
    if needs_eighth:
        if (
            projected is None
            or projected_port is None
            or any(head // 100 % 2 == 0 for head in projected.per_carry)
            or (3322 * (widths[-1] + 1) + 999) // 1000 > owner.max_state_bits
        ):
            return SelectedWidth(
                None, 2, reason="later width needs a closed source seam"
            )
        # Every admitted tick-six head is odd, so tick seven ends in five;
        # the following reversal has a nonzero high digit and grows.
        widths += (widths[-1] + 1,)
    residue = sum(
        channel.select(widths[tick + 1] - widths[tick])
        for tick in range(horizon)
        if demand.contains(tick)
    )
    owner.check_open()
    return SelectedWidth(residue % 9, 2, physical_admission_digits=initial.source_width)
