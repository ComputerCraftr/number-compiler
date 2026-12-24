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
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.arithmetic.fields.prefix_channels import (
    GuardPrecision,
    PhysicalPrefixClock,
    PrefixChannel,
    PrefixMarginUnit,
    select_prefix_channels,
)

from .ports import FiveSourceTransfer
from .prefix_guard import PrefixGuardResult, decimal_width, source_prefix_after_two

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

    def validate(self, owner: FiveReverseTerm) -> None:
        """Recheck the source, phase, exact target, guards and both port seams."""
        if self._owner() is not owner:
            raise ValueError("prefix continuation belongs to another owner")
        owner.require_prefix_issuer(self._issuer)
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
    return FivePrefixContinuation(
        ref(owner), issuer, initial, target, target_guard, transfer
    ), 2


def selected_continued_width(
    owner: FiveReverseTerm, demand: LucasPhaseDemand, channel: WidthChannel
) -> SelectedWidth:
    """Select up to four physical widths from two separately guarded pairs."""
    from .ports import FiveBorderPort

    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("continued width needs its typed phase demand")
    if demand.has_selection_at_or_after(4):
        return SelectedWidth(None, 0, reason="later width needs a closed source seam")
    if owner.max_steps < 4:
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
    clearances = (
        initial.initial_nonoverlap_clearance,
        target.initial_nonoverlap_clearance,
    )
    if any(clearance is None for clearance in clearances):
        return SelectedWidth(None, 2, reason="source clearance is not certified")
    first_clearance, second_clearance = clearances
    assert first_clearance is not None and second_clearance is not None
    selection = select_prefix_channels(
        tuple(
            PrefixChannel(
                name,
                PrefixMarginUnit.DECIMAL_DIGIT,
                clearance,
                PrefixSafety(),
                1,
                GuardPrecision.CONSERVATIVE,
            )
            for name, clearance in (
                ("initial-nonoverlap", first_clearance),
                ("target-nonoverlap", second_clearance),
            )
        ),
        1,
    )
    if selection.copies != 1:
        return SelectedWidth(None, 2, reason="source clearance is not certified")
    PhysicalPrefixClock(selection, 4, owner.max_steps)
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
    widths = (
        initial.source_width,
        initial.first_width,
        target.source_width,
        target.first_width,
        target.second_widths[0],
    )
    residue = sum(
        channel.select(widths[tick + 1] - widths[tick])
        for tick in range(4)
        if demand.contains(tick)
    )
    owner.check_open()
    return SelectedWidth(residue % 9, 2, physical_admission_digits=initial.source_width)
