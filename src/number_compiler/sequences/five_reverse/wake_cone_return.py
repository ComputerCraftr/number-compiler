"""A source-bound six-pair high-cone comparison for an issued wake."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from itertools import count
from typing import TYPE_CHECKING
from weakref import ReferenceType, ref

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import equal_padded_slp_intervals
from number_compiler.arithmetic.carry.reflected_h_power import (
    decimal_slp_from_cells,
    padded_h_execute_slp,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
)

from .padded_edge import (
    FIVE_PADDED_EDGE,
    FIVE_PADDED_EDGE_PHASES,
    FIVE_PADDED_WAKE,
    five_padded_origin,
)
from .padded_train import wake_remaining_clearance, wake_selection

_CONE_SERIAL = count()

if TYPE_CHECKING:
    from .padded_train import FivePaddedWake
    from .source_adapter import FiveReverseSourceAdapter
    from .term import FiveReverseTerm


@dataclass(frozen=True, slots=True, eq=False)
class FiveWakeConeComparison:
    """A finite same-source comparison; it is not an autonomous repeat."""

    _owner: ReferenceType[FiveReverseTerm] = field(repr=False)
    _issuer: ArenaToken = field(repr=False)
    owner_generation: int
    source_generation: int
    emitted_generation: int
    horizon_pairs: int
    compared_high_digits: int
    source_width: int
    emitted_width: int
    crop: int
    high_trim: int
    remaining_clearance: int
    comparison_work: int

    def binding(self) -> tuple[int, ...]:
        return (
            self.owner_generation,
            self.source_generation,
            self.emitted_generation,
            self.horizon_pairs,
            self.compared_high_digits,
            self.source_width,
            self.emitted_width,
            self.crop,
            self.high_trim,
            self.remaining_clearance,
            self.comparison_work,
        )

    def require_live_source(self, owner: FiveReverseTerm) -> None:
        """Authenticate the owner, issuer and source clock."""
        if self._owner() is not owner:
            raise ValueError("wake cone comparison belongs to another owner")
        owner.require_prefix_issuer(self._issuer)
        if owner.generation != self.owner_generation:
            raise ValueError("wake cone comparison belongs to another clock")

    def require_owner(self, owner: FiveReverseTerm, *, max_work: int) -> None:
        """Recheck the finite response against its still-live physical source."""
        self.require_live_source(owner)
        current = owner.checked_wake_cone_comparison(
            horizon_pairs=self.horizon_pairs, max_work=max_work
        )
        if current is None or current.binding() != self.binding():
            raise ValueError("wake cone comparison no longer matches its source")


def compare_issued_wake_cone(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    horizon_pairs: int,
    max_work: int,
) -> FiveWakeConeComparison | None:
    """Compare a wake already authenticated by the live source adapter."""
    return _compare_issued_wake_cone(adapter, scratch_owner, horizon_pairs, max_work)


def _compare_issued_wake_cone(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    horizon_pairs: int,
    max_work: int,
    *,
    _issued_wake: FivePaddedWake | None = None,
) -> FiveWakeConeComparison | None:
    """Check the complete ordered head demand against its actual six-pair image.

    The H cone and output grammar use the live owner's ledger. A positive
    result compares both the source high halo and the physical low edge,
    retaining only the finite comparison and clearance; it grants no
    unchecked later-source or autonomous repeat authority.
    """
    horizon_pairs = require_integer(horizon_pairs, "wake cone horizon", 1)
    max_work = require_integer(max_work, "wake cone comparison work", 1)
    if max_work < 4:
        raise BlockContextBudgetExceeded("wake cone comparison cannot fund both seams")
    owner = adapter.term
    source = adapter.source
    owner.check_open()
    adapter.validate_source(source)
    issuer = source.issuer
    generation = owner.generation
    wake = (
        adapter.cached_wake(source, scratch_owner)
        if _issued_wake is None
        else _issued_wake
    )
    if wake is None:
        return None
    if wake.source is not source:
        raise ValueError("wake cone belongs to another source")
    wake_binding = wake.binding()
    wake.guard.validate(wake.pairs, wake.clearance)
    total_pairs = 6 + horizon_pairs
    if (
        wake.pairs < total_pairs
        or owner.max_steps < 2 * total_pairs
        or wake_selection(wake.clearance, total_pairs).copies != total_pairs
    ):
        return None
    source_width = wake.guard.source_width
    # m=2 physical high digits, plus the conservative two-cell cone per pair.
    high_count = 2 + 2 * horizon_pairs + 2
    remaining = wake_remaining_clearance(wake.clearance, 6)
    low_count = len(FIVE_PADDED_EDGE) + len(FIVE_PADDED_WAKE) + remaining
    if (
        high_count + max(low_count, wake.guard.first_unproved) + 2 * total_pairs
        > source_width
    ):
        return None
    # Use the same source-width envelope as the H operator, before conversion.
    if (3322 * (source_width + 13) + 999) // 1000 > owner.max_state_bits:
        return None
    ledger = owner.resource_ledger
    arena = LedgerSLPArena(
        ledger, f"five-wake-cone-compare-{next(_CONE_SERIAL)}", "five_wake_cone"
    )
    work = 0

    def charge() -> None:
        nonlocal work
        work += 1

    try:
        with ledger.reservation(scratch_owner, entries=max_work, nodes=6 * max_work):
            with ledger.reservation(
                scratch_owner, entries=3 * source_width, nodes=3 * source_width
            ):
                digits = digits_lsd(source.seed, 10)
                if len(digits) != source_width or not digits[-1]:
                    raise ValueError("wake cone source width or normalization changed")
                initial = arena.word(digits[::-1])
                del digits
            emitted = padded_h_execute_slp(
                source.seed,
                12,
                5,
                ledger=ledger,
                scratch_owner=scratch_owner,
                max_state_bits=owner.max_state_bits,
                emit=lambda cells, root, even: decimal_slp_from_cells(
                    cells, root, 5, arena, scratch_owner, even=even
                ),
            )
            emitted_width = arena.nodes[emitted].length
            if high_count + low_count + 2 * horizon_pairs > emitted_width:
                return None
            crop = five_padded_origin(6)
            high_trim = 12 - crop - (emitted_width - source_width)
            if not 0 <= high_trim <= 12:
                raise ArithmeticError("wake cone physical width disagrees with trim")
            if not equal_padded_slp_intervals(
                arena,
                initial,
                emitted,
                0,
                0,
                high_count,
                max_work=max_work - work,
                on_work=charge,
            ):
                return None
            if not equal_padded_slp_intervals(
                arena,
                initial,
                emitted,
                source_width - len(FIVE_PADDED_EDGE),
                emitted_width - len(FIVE_PADDED_EDGE),
                len(FIVE_PADDED_EDGE),
                max_work=max_work - work,
                on_work=charge,
            ):
                return None
        owner.require_prefix_issuer(issuer)
        adapter.validate_source(source)
        if (
            owner.generation != generation
            or wake.binding() != wake_binding
            or (
                _issued_wake is None
                and adapter.cached_wake(source, scratch_owner) is not wake
            )
        ):
            raise ValueError("wake cone source or clock changed")
        wake.guard.validate(wake.pairs, wake.clearance)
        return FiveWakeConeComparison(
            ref(owner),
            issuer,
            generation,
            0,
            12,
            horizon_pairs,
            high_count,
            source_width,
            emitted_width,
            crop,
            high_trim,
            remaining,
            work,
        )
    finally:
        arena.dispose()


def select_wake_cone_pair_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    receipt: FiveWakeConeComparison,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    max_work: int,
) -> SelectedWidth:
    """Read complete-pair width changes from the authenticated emitted source.

    The shared source theorem transports both physical tick effects at each
    admitted pair. Isolated ticks still decline on this pair-based route.
    """
    if type(receipt) is not FiveWakeConeComparison:
        raise TypeError("wake cone width needs its source-issued comparison")
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("wake cone width needs its typed phase demand and channel")
    max_work = require_integer(max_work, "wake cone width work", 1)
    owner = adapter.term
    receipt.require_owner(owner, max_work=max_work)
    return _select_verified_wake_cone_pair_width(
        adapter, receipt, demand, channel, max_work
    )


def _select_verified_wake_cone_pair_width(
    adapter: FiveReverseSourceAdapter,
    receipt: FiveWakeConeComparison,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    max_work: int,
) -> SelectedWidth:
    """Consume a freshly issued or immediately rechecked cone comparison."""
    owner = adapter.term
    if demand.empty:
        return SelectedWidth(0, 0)
    if demand.has_selection_at_or_after(2 * receipt.horizon_pairs):
        return SelectedWidth(None, 0, reason="wake cone horizon is exhausted")
    if (demand.required | demand.forbidden) & 1 or (
        demand.horizon % 2 and demand.contains(demand.horizon - 1)
    ):
        return SelectedWidth(None, 0, reason="wake cone needs both ticks of each pair")
    pair_demand = LucasPhaseDemand(
        demand.horizon // 2, demand.required >> 1, demand.forbidden >> 1
    )
    phase_count = min(6, receipt.horizon_pairs)
    source = adapter.source
    halo = 2 * phase_count + 2
    work = (
        2 * source.seed.bit_length()
        + 4 * receipt.source_width
        + 4 * halo
        + 1024
        + 72 * (demand.horizon.bit_length() + 1)
    )
    if receipt.comparison_work + work > max_work:
        raise BlockContextBudgetExceeded("wake cone width cannot fund source guard")
    from .prefix_guard import guard_from_source_parts
    from .wake_reblocking import (
        advance_authenticated_high_face,
        require_consistent_width_guard,
    )

    with owner.reserve_scratch(entries=work, nodes=4 * work):
        high_value = source.seed // 10 ** (receipt.source_width - halo)
        high = [0] * halo
        try:
            for index in range(halo - 1, -1, -1):
                high_value, high[index] = divmod(high_value, 10)
            if high_value or high[0] == 0:
                raise ValueError("wake cone source high head lost normalization")
            width = receipt.source_width
            increments: list[int] = []
            safety = PrefixSafety()
            for phase_index in range(phase_count):
                phase = FIVE_PADDED_EDGE_PHASES[phase_index]
                zeros = 0
                while zeros < len(phase) and phase[zeros] == 0:
                    zeros += 1
                if zeros == len(phase):
                    raise ArithmeticError("wake phase lost its physical inlet")
                high_four = 1000 * high[0] + 100 * high[1] + 10 * high[2] + high[3]
                guard = guard_from_source_parts(
                    width, 3, high_four, zeros, phase[zeros]
                )
                if (
                    guard is None
                    or guard.width_effect is None
                    or guard.second_widths is None
                ):
                    return SelectedWidth(
                        None, 0, reason="wake cone source width guard declined"
                    )
                require_consistent_width_guard(
                    guard, width, width - zeros + int(phase[zeros] >= 2)
                )
                safety = safety.then(guard.width_effect)
                next_width = guard.second_widths[0]
                middle = guard.first_width
                if middle is None:
                    raise ArithmeticError("wake cone lost its first physical width")
                increments.append(
                    channel.select(middle - width) + channel.select(next_width - middle)
                )
                width = next_width
                if phase_index + 1 < phase_count:
                    advanced = advance_authenticated_high_face(
                        guard,
                        high,
                        len(high) - 2,
                        lambda: owner.resource_ledger.bump(
                            FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS
                        ),
                    )
                    high.clear()
                    high = advanced
            if safety.delta != width - receipt.source_width:
                raise ArithmeticError("wake cone ordered width effect disagrees")
            masses = pair_demand.masses(6, modulus=9)
            residue = sum(masses[i] * delta for i, delta in enumerate(increments)) % 9
        finally:
            high.clear()
        receipt.require_live_source(owner)
        return SelectedWidth(
            residue,
            0,
            physical_admission_digits=receipt.emitted_width,
            source_port_layers=2 * phase_count,
        )


def selected_initial_wake_cone_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    max_work: int,
) -> SelectedWidth | None:
    """Issue once and project the initial source under its finite cone guard."""
    from .padded_train import FivePaddedWake, issue_five_padded_train

    owner = adapter.term
    owner.check_open()
    adapter.validate_source(adapter.source)
    owner.require_prefix_issuer(adapter.source.issuer)
    if owner.generation != 0:
        return None
    horizon_pairs = (demand.horizon + 1) // 2
    if horizon_pairs < 3 or 2 * (6 + horizon_pairs) > owner.max_steps:
        return None
    issued = issue_five_padded_train(
        adapter, scratch_owner, physical_ticks=2 * (6 + horizon_pairs)
    )
    if issued is None:
        return None
    try:
        if type(issued) is not FivePaddedWake:
            return None
        comparison = _compare_issued_wake_cone(
            adapter, scratch_owner, horizon_pairs, max_work, _issued_wake=issued
        )
        if comparison is None:
            return None
        selected = _select_verified_wake_cone_pair_width(
            adapter, comparison, demand, channel, max_work
        )
        # The periodic theorem transports the emitted pair deltas back to
        # this initial source; keep the reported coordinate at generation 0.
        return replace(selected, physical_admission_digits=comparison.source_width)
    finally:
        owner.resource_ledger.release(
            scratch_owner, entries=1, nodes=issued.retained_nodes
        )
