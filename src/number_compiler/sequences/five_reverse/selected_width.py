"""Source-owned physical width admission for a selected five-reversal pair."""

from __future__ import annotations

from contextlib import AbstractContextManager
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.resources.ledger import ResourceLedger

from .prefix_guard import MAX_PREFIX_DIGITS, PrefixGuardResult, source_prefix_after_two
from .spatial_hermite import FiveSpatialHermiteMixin

if TYPE_CHECKING:
    from .prefix_admission import FivePrefixAdmission
    from .prefix_continuation import FivePrefixContinuation
    from .term import FiveReverseTerm


class FiveSelectedWidthMixin(FiveSpatialHermiteMixin):
    """Issue bounded selected widths from the existing source owner."""

    __slots__ = ()
    seed: int
    generation: int
    max_steps: int
    resource_ledger: ResourceLedger
    _issuer: ArenaToken

    def check_open(self) -> None:
        raise NotImplementedError

    def reserve_scratch(
        self, *, entries: int, nodes: int
    ) -> AbstractContextManager[None]:
        """Charge a bounded source operation to this term's scratch owner."""
        return self.resource_ledger.reservation(
            self._scratch_owner, entries=entries, nodes=nodes
        )

    def source_prefix_after_two(self, width: int) -> PrefixGuardResult | None:
        """Observe an original-source prefix only under the finite two-tick guard."""
        self.check_open()
        self._adapter.validate_source(self._source)
        width = require_integer(width, "source prefix width", 2, MAX_PREFIX_DIGITS)
        if self.max_steps < 2:
            raise BlockContextBudgetExceeded("prefix observer exceeds its step budget")
        width_bound = max(1, (self.seed.bit_length() * 30103 + 99999) // 100000)
        scratch = 4 * (width_bound + width + 2)
        with self.reserve_scratch(entries=scratch, nodes=scratch):
            return source_prefix_after_two(
                self.seed, width, max_state_bits=self.max_state_bits
            )

    def require_prefix_issuer(self, issuer: ArenaToken) -> None:
        """Check the live exact issuer before issuing or reading a prefix menu."""
        self.check_open()
        if type(issuer) is not ArenaToken or self._issuer is not issuer:
            raise ValueError("prefix observation belongs to another issuer")
        self._adapter.validate_source(self._source)

    def validate_prefix_observation(
        self, issuer: ArenaToken, expected: PrefixGuardResult
    ) -> None:
        """Recheck the complete finite menu against this live source."""
        with self._lock:
            self.require_prefix_issuer(issuer)
            if self.source_prefix_after_two(expected.width) != expected:
                raise ValueError("prefix observation no longer matches its source")

    def admit_source_prefix(self, width: int) -> FivePrefixAdmission | None:
        """Issue a finite source-bound menu without authorizing a continuation."""
        from .prefix_admission import issue_five_prefix

        with self._lock:
            return issue_five_prefix(cast("FiveReverseTerm", self), self._issuer, width)

    def prefix_continuation_attempt(
        self, width: int
    ) -> tuple[FivePrefixContinuation | None, int]:
        """Reissue one guard on this owner's exact two-tick target."""
        from .prefix_continuation import issue_prefix_continuation

        with self._lock:
            return issue_prefix_continuation(
                cast("FiveReverseTerm", self), self._issuer, width
            )

    def admit_prefix_continuation(self, width: int) -> FivePrefixContinuation | None:
        """Read the finite receipt without granting repeat authority."""
        return self.prefix_continuation_attempt(width)[0]

    def selected_pair_width(
        self, demand: LucasPhaseDemand, channel: WidthChannel
    ) -> SelectedWidth:
        """Read the pair's ordered head, low seam and physical width from the source."""
        self.check_open()
        self._adapter.validate_source(self._source)
        if demand.empty or self.seed == 0:
            return SelectedWidth(0, 0)
        selected_first = demand.contains(0)
        selected_second = demand.contains(1)
        if demand.has_selection_at_or_after(2):
            if not demand.has_selection_at_or_after(4):
                from .wake_reblocking import selected_initial_wake_width_events

                try:
                    with self._lock:
                        selected = selected_initial_wake_width_events(
                            cast("FiveReverseTerm", self), self._issuer, demand, channel
                        )
                except BlockContextBudgetExceeded:
                    selected = None
                if selected is not None:
                    return selected
            if not demand.has_selection_at_or_after(8):
                from .prefix_continuation import selected_continued_width

                return selected_continued_width(
                    cast("FiveReverseTerm", self), demand, channel
                )
            if not demand.has_selection_at_or_after(24):
                from .wake_width import selected_wake_width

                issuer = self._issuer
                selected = selected_wake_width(
                    cast("FiveReverseTerm", self),
                    demand,
                    channel,
                    lambda: self.require_prefix_issuer(issuer),
                )
                if selected is not None:
                    return selected
            if channel is WidthChannel.WIDTH:
                import os

                if (
                    os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT")
                    == "1"
                ):
                    from .padded_edge import FIVE_PADDED_LOW_SUFFIX

                    pairs = (demand.horizon + 1) // 2
                    if (
                        self.generation == 0
                        and not (demand.required | demand.forbidden) & 1
                        and not (
                            demand.horizon % 2 and demand.contains(demand.horizon - 1)
                        )
                        and 2 * (6 + pairs) <= self.max_steps
                        and self.seed % 10**9 == FIVE_PADDED_LOW_SUFFIX
                    ):
                        from .wake_cone_return import selected_initial_wake_cone_width

                        width_bound = (
                            self.seed.bit_length() * 30103 + 99999
                        ) // 100000 + 1
                        comparison_work = 64 * (width_bound + 2 * pairs + 5)
                        max_work = (
                            comparison_work
                            + 2 * self.seed.bit_length()
                            + 4 * width_bound
                            + 2048
                            + 72 * (demand.horizon.bit_length() + 1)
                        )
                        try:
                            with self._lock:
                                selected = selected_initial_wake_cone_width(
                                    self._adapter,
                                    self._scratch_owner,
                                    demand,
                                    channel,
                                    max_work,
                                )
                        except BlockContextBudgetExceeded:
                            selected = None
                        if selected is not None and selected.residue_mod9 is not None:
                            return selected
            return SelectedWidth(
                None, 0, reason="later selected width needs a closed source seam"
            )
        admitted = 2 if selected_second else 1 if selected_first else 0
        if admitted > self.max_steps:
            return SelectedWidth(
                None, 0, reason="selected physical pair exceeds the admission budget"
            )
        if not admitted:
            return SelectedWidth(0, 0)

        if self.seed.bit_length() > 4096:
            return SelectedWidth(
                None, 0, reason="source exceeds the bounded decimal aperture"
            )

        # Every source digit is read once. Its leading pair fixes the next
        # multiplication's low two digits, including the odd/even carry seam.
        # Its trailing zero run and first surviving digit fix the first trim.
        width_bound = (self.seed.bit_length() * 30103 + 99999) // 100000 + 1
        with self.reserve_scratch(entries=2 * width_bound, nodes=2 * width_bound):
            digits = str(self.seed)
            source_width = len(digits)
            trimmed = digits.rstrip("0")
            trailing = source_width - len(trimmed)
            inlet = ord(trimmed[-1]) - 48
            first_width = source_width - trailing + (inlet >= 2)
            first_change = first_width - source_width
            if (10**first_width - 1).bit_length() > self.max_state_bits:
                return SelectedWidth(
                    None,
                    0,
                    reason="first physical width exceeds the admission bound",
                    physical_admission_digits=source_width,
                )
            residue = channel.select(first_change) if selected_first else 0
            if selected_second:
                leading = ord(digits[0]) - 48
                second = ord(digits[1]) - 48 if source_width > 1 else 0
                low_pair = 5 * leading + 50 * (second % 2)
                trim = int(low_pair % 10 == 0)
                next_inlet = low_pair // 10 if trim else 5
                second_change = -trim + int(next_inlet >= 2)
                second_width = first_width + second_change
                if (10**second_width - 1).bit_length() > self.max_state_bits:
                    return SelectedWidth(
                        None,
                        0,
                        reason="second physical width exceeds the admission bound",
                        physical_admission_digits=source_width,
                    )
                residue += channel.select(second_change)
        self.check_open()
        self._adapter.validate_source(self._source)
        return SelectedWidth(residue % 9, 0, physical_admission_digits=source_width)


def selected_paired_width(
    seed: int,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    *,
    max_steps: int,
    max_state_bits: int,
) -> SelectedWidth:
    """Contract the selected first physical pair when every later tick is excluded."""
    seed = require_integer(seed, "five-reversal source", 0)
    max_steps = require_integer(max_steps, "five-reversal step budget", 0)
    max_state_bits = require_integer(max_state_bits, "five-reversal bit budget", 1)
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("five-reversal selected width needs its typed demand")
    if seed.bit_length() > max_state_bits:
        return SelectedWidth(None, 0, reason="source exceeds the state-bit budget")
    from .term import FiveReverseTerm

    with FiveReverseTerm(
        seed, 0, max_steps=max_steps, max_state_bits=max_state_bits
    ) as owner:
        return owner.selected_pair_width(demand, channel)
