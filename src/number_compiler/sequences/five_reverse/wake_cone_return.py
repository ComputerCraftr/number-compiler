"""A source-bound six-pair high-cone comparison for an issued wake."""

from __future__ import annotations

from collections.abc import Callable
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
from number_compiler.arithmetic.automata.word_period import anchored_prefix_period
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
    FIVE_PADDED_LOW_SUFFIX,
    FIVE_PADDED_MOVER,
    FIVE_PADDED_WAKE,
    five_high_face_trim,
    five_padded_origin,
    five_stage_port,
    join_five_stage_ports,
)
from .padded_train import wake_remaining_clearance, wake_selection

_CONE_SERIAL = count()

if TYPE_CHECKING:
    from .padded_train import FiveMoverWake, FivePaddedWake
    from .source_adapter import FiveReverseSourceAdapter
    from .term import FiveReverseTerm


@dataclass(frozen=True, slots=True)
class _CompiledWakePhase:
    """The ordered source cells used by one checked grammar action."""

    low: tuple[int, int]
    high: tuple[int, int, int, int]
    high_trim: int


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
    source_work_bound: int = 0
    compiled_phases: tuple[_CompiledWakePhase, ...] = field(default=(), repr=False)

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
            self.source_work_bound,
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
    *,
    acquired_high: tuple[int, ...] | None = None,
) -> SelectedWidth:
    """Consume a freshly issued or immediately rechecked cone comparison."""
    owner = adapter.term
    receipt.require_live_source(owner)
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
    phases = receipt.compiled_phases
    if phases and len(phases) != len(FIVE_PADDED_EDGE_PHASES):
        raise ValueError("compiled wake phase count changed")
    source = adapter.source
    adapter.validate_source(source)
    halo = 2 * phase_count + 2
    work = (
        2 * source.seed.bit_length()
        + 4 * receipt.source_width
        + (2 if acquired_high is not None else 4) * halo
        + 1024
        + 72 * (demand.horizon.bit_length() + 1)
    )
    if receipt.comparison_work + receipt.source_work_bound + work > max_work:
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
            if acquired_high is None:
                for index in range(halo - 1, -1, -1):
                    high_value, high[index] = divmod(high_value, 10)
                if high_value or high[0] == 0:
                    raise ValueError("wake cone source high head lost normalization")
            else:
                if type(acquired_high) is not tuple or len(acquired_high) < halo:
                    raise ValueError("wake cone acquired high extent changed")
                reconstructed = 0
                for index, digit in enumerate(acquired_high[:halo]):
                    if type(digit) is not int or not 0 <= digit < 10:
                        raise ValueError("wake cone acquired high digit changed")
                    high[index] = digit
                    reconstructed = 10 * reconstructed + digit
                if high[0] == 0 or reconstructed != high_value:
                    raise ValueError("wake cone acquired high source changed")
            width = receipt.source_width
            increments: list[int] = []
            effects: list[PrefixSafety] = []
            safety = PrefixSafety()
            for phase_index in range(phase_count):
                phase = FIVE_PADDED_EDGE_PHASES[phase_index]
                zeros = 0
                while zeros < len(phase) and phase[zeros] == 0:
                    zeros += 1
                if zeros == len(phase):
                    raise ArithmeticError("wake phase lost its physical inlet")
                expected_trim = None
                if phases:
                    compiled = phases[phase_index]
                    if compiled.low != (phase[0], phase[1]) or compiled.high != (
                        high[0],
                        high[1],
                        high[2],
                        high[3],
                    ):
                        raise ValueError("compiled wake ordered source ports changed")
                    expected_trim = compiled.high_trim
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
                effects.append(guard.width_effect)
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
                        expected_trim=expected_trim,
                    )
                    high.clear()
                    high = advanced
                elif expected_trim is not None and (
                    five_high_face_trim(high[0], high[1]) != expected_trim
                ):
                    raise ValueError("compiled wake high trim changed")
            if safety.delta != width - receipt.source_width:
                raise ArithmeticError("wake cone ordered width effect disagrees")
            if phase_count == len(FIVE_PADDED_EDGE_PHASES):
                if width != receipt.emitted_width:
                    raise ValueError(
                        "wake cone returned width disagrees with source ports"
                    )
                laps, tail = divmod(receipt.horizon_pairs, phase_count)
                funded = safety.repeat(laps)
                for effect in effects[:tail]:
                    funded = funded.then(effect)
            else:
                funded = safety
            if min(receipt.source_width, receipt.emitted_width) + funded.minimum < 1:
                return SelectedWidth(
                    None, 0, reason="wake cone width margin is exhausted"
                )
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


def periodic_reissues_fit(
    *,
    clearance: int,
    source_slack: int,
    emitted_slack: int,
    high_trim: int,
    horizon_pairs: int,
) -> bool:
    """Compose every covered wake reissue without enumerating its laps."""
    pairs_per_lap = len(FIVE_PADDED_EDGE_PHASES)
    ticks_per_lap = 2 * pairs_per_lap
    crop = five_padded_origin(pairs_per_lap)
    if len(FIVE_PADDED_WAKE) + crop != ticks_per_lap:
        raise ArithmeticError("wake insertion and crop do not compose")
    if not 0 <= high_trim <= 2 * pairs_per_lap:
        raise ArithmeticError("wake high trim is outside its ordered law")
    width_delta = ticks_per_lap - crop - high_trim
    # Each lap consumes one crop of the low word, two causal cells per
    # pair from the high demand, and the same number of temporal margin
    # cells. Its signed width change is included in the remaining slack.
    slack_gain = 2 * ticks_per_lap + crop + width_delta
    if slack_gain < 0 or width_delta > ticks_per_lap:
        raise ArithmeticError("wake reissue does not preserve its margins")
    laps = 1 + horizon_pairs // pairs_per_lap
    clearance_effect = PrefixSafety(-ticks_per_lap, -ticks_per_lap).repeat(laps)
    margin_effect = PrefixSafety(slack_gain, 0).repeat(laps - 1)
    return (
        clearance - 1 + clearance_effect.minimum >= 0
        and source_slack + margin_effect.minimum >= 0
        and emitted_slack + margin_effect.minimum >= 0
    )


def acquire_wake_high_prefix(seed: int, width: int, count: int) -> tuple[int, ...]:
    """Read only the already-funded high interval of a normalized source."""
    value = seed // 10 ** (width - count)
    high = [0] * count
    for index in range(count - 1, -1, -1):
        value, high[index] = divmod(value, 10)
    if value or not high[0]:
        raise ValueError("periodic wake source width or normalization changed")
    return tuple(high)


@dataclass(frozen=True, slots=True)
class _CompiledHighWake:
    phases: tuple[_CompiledWakePhase, ...]
    total_trim: int
    work: int


def _compile_wake_high(high: tuple[int, ...]) -> _CompiledHighWake | None:
    """Check one ordered six-pair return against an acquired source prefix."""
    period_size, comparisons = anchored_prefix_period(high[1:])
    if period_size is None:
        return None
    tail_length = len(high) - 1
    if type(period_size) is not int or not 0 < 2 * period_size <= tail_length:
        raise ArithmeticError("anchored wake period has invalid extent")
    # Authenticate the complete finite shifted prefix, including a partial
    # last copy, against the same acquired source. The reservation above
    # already covers this linear check and its comparisons are charged.
    for offset in range(tail_length - period_size):
        comparisons += 1
        if high[1 + offset] != high[1 + period_size + offset]:
            raise ArithmeticError("anchored wake period disagrees with source")
    head: tuple[int, ...] = (high[0],)
    period = high[1 : 1 + period_size]
    original_head, original_period = head, period

    def cell(prefix: tuple[int, ...], cycle: tuple[int, ...], index: int) -> int:
        if index < 0:
            return 0
        if index < len(prefix):
            return prefix[index]
        return cycle[(index - len(prefix)) % len(cycle)]

    total_trim = 0
    transition_work = 0
    phases: list[_CompiledWakePhase] = []
    for low in FIVE_PADDED_EDGE_PHASES:
        a, b = cell(head, period, 0), cell(head, period, 1)
        trim = five_high_face_trim(a, b)
        phases.append(
            _CompiledWakePhase(
                (low[0], low[1]),
                (a, b, cell(head, period, 2), cell(head, period, 3)),
                trim,
            )
        )
        total_trim += trim
        boundary = max(0, len(head) + 2 - trim)

        def output(
            index: int,
            prefix: tuple[int, ...] = head,
            cycle: tuple[int, ...] = period,
            shift: int = trim,
        ) -> int:
            j = index + shift
            left = five_stage_port(cell(prefix, cycle, j), cell(prefix, cycle, j - 1))
            right = five_stage_port(
                cell(prefix, cycle, j - 1), cell(prefix, cycle, j - 2)
            )
            return join_five_stage_ports(left, right).digit

        new_head = tuple(output(i) for i in range(boundary))
        new_period = tuple(output(i) for i in range(boundary, boundary + period_size))
        transition_work += boundary + period_size
        if not new_head or new_head[0] == 0:
            return None
        head, period = new_head, new_period
    equality_length = max(len(original_head), len(head)) + period_size
    for i in range(equality_length):
        if cell(original_head, original_period, i) != cell(head, period, i):
            return None
    return _CompiledHighWake(
        tuple(phases),
        total_trim,
        comparisons + period_size + transition_work + equality_length + 1,
    )


def periodic_issued_wake_cone(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    wake: FivePaddedWake,
    horizon_pairs: int,
    max_work: int,
    *,
    on_reserve: Callable[[int], None] | None = None,
) -> FiveWakeConeComparison | None:
    """Prove one six-pair return of a finite source using a periodic high grammar."""
    owner = adapter.term
    source = adapter.source
    issuer = source.issuer
    generation = owner.generation
    if wake.source is not source:
        raise ValueError("periodic wake belongs to another source")
    binding = wake.binding()
    wake.guard.validate(wake.pairs, wake.clearance)
    total_pairs = 6 + horizon_pairs
    if (
        wake.pairs < total_pairs
        or owner.max_steps < 2 * total_pairs
        or wake_selection(wake.clearance, total_pairs).copies != total_pairs
    ):
        return None
    source_width = wake.guard.source_width
    high_count = 2 * horizon_pairs + 4
    input_count = high_count + 12
    remaining = wake_remaining_clearance(wake.clearance, 6)
    low_count = len(FIVE_PADDED_EDGE) + len(FIVE_PADDED_WAKE) + remaining
    source_slack = source_width - (
        input_count + max(low_count, wake.guard.first_unproved) + 2 * total_pairs
    )
    if (
        source_slack < 0
        or (3322 * (source_width + 2 * total_pairs) + 999) // 1000
        > owner.max_state_bits
    ):
        return None
    # The period finder is linear in this authenticated source interval.
    # Reserve its prefix, Z-scan and six bounded grammar transitions first.
    work_bound = (
        2 * source.seed.bit_length() + 4 * source_width + 24 * input_count + 512
    )
    if work_bound > max_work:
        raise BlockContextBudgetExceeded(
            "periodic wake grammar cannot fund source work"
        )
    with owner.resource_ledger.reservation(
        scratch_owner,
        entries=3 * source_width + 12 * input_count,
        nodes=3 * source_width + 12 * input_count,
    ):
        if on_reserve is not None:
            on_reserve(work_bound)
        high = acquire_wake_high_prefix(source.seed, source_width, input_count)
        compiled = _compile_wake_high(high)
        if compiled is None:
            return None
        total_trim = compiled.total_trim
        crop = five_padded_origin(6)
        emitted_width = source_width + 12 - crop - total_trim
        emitted_slack = emitted_width - (high_count + low_count + 2 * horizon_pairs)
        if emitted_slack < 0:
            return None
        if not periodic_reissues_fit(
            clearance=wake.clearance,
            source_slack=source_slack,
            emitted_slack=emitted_slack,
            high_trim=total_trim,
            horizon_pairs=horizon_pairs,
        ):
            return None
        owner.require_prefix_issuer(issuer)
        adapter.validate_source(source)
        if owner.generation != generation or wake.binding() != binding:
            raise ValueError("periodic wake source or clock changed")
        wake.guard.validate(wake.pairs, wake.clearance)
        work = compiled.work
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
            total_trim,
            remaining,
            work,
            source_work_bound=work_bound - work,
            compiled_phases=compiled.phases,
        )


def select_mover_wake_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    wake: FiveMoverWake,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    max_work: int,
) -> SelectedWidth | None:
    """Consume an actual finite mover supply with an independent high cone."""
    owner = adapter.term
    source = adapter.source
    issuer = source.issuer
    generation = owner.generation
    binding = wake.binding()

    def validate_handoff() -> None:
        owner.require_prefix_issuer(issuer)
        adapter.validate_source(source)
        if owner.generation != generation or wake.binding() != binding:
            raise ValueError("mover wake source or clock changed")

    if any(
        type(value) is not int
        for value in (wake.pairs, wake.clearance, wake.blocks, wake.width)
    ):
        raise ValueError("mover wake dimensions changed")
    horizon_pairs = (demand.horizon + 1) // 2
    required_pairs = horizon_pairs + len(FIVE_PADDED_EDGE_PHASES)
    if (
        wake.source is not source
        or wake.pairs != required_pairs
        or not 1 <= wake.blocks <= required_pairs
        or (wake.blocks < horizon_pairs and wake.blocks < len(FIVE_PADDED_EDGE_PHASES))
        or wake.clearance < 3
        or wake.clearance % 2 != 1
        or owner.max_steps < 2 * required_pairs
    ):
        return None
    high_count = 2 * horizon_pairs + 4
    input_count = high_count + 24
    low_count = (
        len(FIVE_PADDED_EDGE) + wake.clearance + len(FIVE_PADDED_MOVER) * wake.blocks
    )
    # The authenticated run itself covers every requested physical pair.
    # Its first six phases suffice to select the periodic ordered response.
    source_slack = wake.width - (input_count + low_count + 2 * required_pairs)
    if (
        source_slack < 0
        or (3322 * (wake.width + 2 * required_pairs) + 999) // 1000
        > owner.max_state_bits
    ):
        return None
    # Source rebinding uses bounded powers, divisions and digit arithmetic in
    # addition to the high grammar; reserve these before constructing them.
    work_bound = 2 * source.seed.bit_length() + 10 * wake.width + 24 * input_count + 512
    if work_bound > max_work:
        raise BlockContextBudgetExceeded("mover wake cannot fund its high source")
    borrowed_count = 2 * min(len(FIVE_PADDED_EDGE_PHASES), horizon_pairs) + 2
    with owner.resource_ledger.reservation(
        scratch_owner, entries=borrowed_count, nodes=borrowed_count
    ):
        with owner.resource_ledger.reservation(
            scratch_owner,
            entries=3 * wake.width + 12 * input_count,
            nodes=3 * wake.width + 12 * input_count,
        ):
            # Rebind the claimed ordered low source to the live integer in one
            # geometric comparison. No phase or emitted endpoint is inferred.
            edge_width = len(FIVE_PADDED_EDGE)
            edge_scale = 10**edge_width
            clear_scale = 10**wake.clearance
            block_scale = 10 ** len(FIVE_PADDED_MOVER)
            mover_scale = block_scale**wake.blocks
            clear_value = (clear_scale - 1) // 3
            block_value = int("".join(map(str, reversed(FIVE_PADDED_MOVER))))
            mover_value = block_value * ((mover_scale - 1) // (block_scale - 1))
            low = source.seed // edge_scale
            if (
                source.seed % edge_scale != FIVE_PADDED_LOW_SUFFIX
                or low % clear_scale != clear_value
                or (low // clear_scale) % mover_scale != mover_value
            ):
                raise ValueError("mover wake ordered source changed")
            high = acquire_wake_high_prefix(source.seed, wake.width, input_count)
            compiled = _compile_wake_high(high)
            if compiled is None:
                return None
            crop = five_padded_origin(6)
            emitted_width = wake.width + 12 - crop - compiled.total_trim
            if emitted_width < high_count + low_count + 2 * horizon_pairs:
                return None
            reacquisition_work = 0
            if wake.blocks < horizon_pairs:
                # Six physically checked pairs leave the unconsumed supplier
                # prefix in place. Only the missing post-six cells are read.
                from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
                from number_compiler.arithmetic.carry.padded_h_selected_band import (
                    issued_five_direct_band,
                )
                from number_compiler.resources.metric_keys.five_reverse import (
                    FIVE_REVERSE_MOVER_REISSUE_WORK,
                )

                retained_blocks = wake.blocks - len(FIVE_PADDED_EDGE_PHASES)
                reissues = horizon_pairs - wake.blocks
                start = (
                    len(FIVE_PADDED_EDGE)
                    + len(FIVE_PADDED_WAKE)
                    + wake.clearance
                    + len(FIVE_PADDED_MOVER) * retained_blocks
                )
                supplied_cells = len(FIVE_PADDED_EDGE_PHASES) * len(FIVE_PADDED_MOVER)
                count = supplied_cells + 2 * reissues + 1
                if start + count + high_count + 2 * horizon_pairs >= emitted_width:
                    return None
                halo = 2 * min(6, horizon_pairs) + 2
                selection_work = (
                    2 * source.seed.bit_length()
                    + 4 * wake.width
                    + 2 * halo
                    + 1024
                    + 72 * (demand.horizon.bit_length() + 1)
                )
                allowance = max_work - work_bound - selection_work
                if allowance < count:
                    raise BlockContextBudgetExceeded(
                        "mover wake cannot fund source reacquisition"
                    )
                meter = HWorkMeter(allowance)
                visited = 0
                matches = True

                def compare_digit(digit: int) -> bool:
                    nonlocal matches, visited
                    meter.charge()
                    if type(digit) is not int or not 0 <= digit < 10:
                        raise ValueError("mover wake reissue returned invalid digit")
                    index = visited
                    if index >= count or not matches:
                        raise ValueError("mover wake reissue returned wrong extent")
                    visited += 1
                    expected = (
                        FIVE_PADDED_MOVER[index % len(FIVE_PADDED_MOVER)]
                        if index < supplied_cells
                        else 3
                        if index < supplied_cells + 2
                        else FIVE_PADDED_MOVER[
                            (index - supplied_cells - 2) % len(FIVE_PADDED_MOVER)
                        ]
                    )
                    matches = digit == expected
                    return matches

                try:
                    emitted = issued_five_direct_band(
                        source.seed,
                        12,
                        start,
                        count,
                        ledger=owner.resource_ledger,
                        scratch_owner=scratch_owner,
                        max_state_bits=owner.max_state_bits,
                        max_projection_work=allowance,
                        work_meter=meter,
                        on_digit=compare_digit,
                    )
                    validate_handoff()
                    if (
                        type(emitted.digits) is not tuple
                        or emitted.digits
                        or emitted.streamed is not True
                        or type(emitted.visited) is not int
                        or emitted.visited != visited
                        or visited < 1
                        or (matches and visited != count)
                    ):
                        raise ValueError("mover wake reissue returned wrong extent")
                    if not matches:
                        return None
                finally:
                    reacquisition_work = meter.used
                    owner.resource_ledger.bump(
                        FIVE_REVERSE_MOVER_REISSUE_WORK, meter.used
                    )
            validate_handoff()
            receipt = FiveWakeConeComparison(
                ref(owner),
                issuer,
                generation,
                0,
                12,
                horizon_pairs,
                high_count,
                wake.width,
                emitted_width,
                crop,
                compiled.total_trim,
                wake.clearance,
                compiled.work,
                source_work_bound=work_bound - compiled.work + reacquisition_work,
                compiled_phases=compiled.phases,
            )
            borrowed_high = high[:borrowed_count]
            del high
        return _select_verified_wake_cone_pair_width(
            adapter, receipt, demand, channel, max_work, acquired_high=borrowed_high
        )


def selected_initial_wake_cone_width(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    max_work: int,
) -> SelectedWidth | None:
    """Issue once and project the initial source under its finite cone guard."""
    from .padded_train import FiveMoverWake, FivePaddedWake, issue_five_padded_train

    owner = adapter.term
    owner.check_open()
    adapter.validate_source(adapter.source)
    owner.require_prefix_issuer(adapter.source.issuer)
    if owner.generation != 0:
        return None
    horizon_pairs = (demand.horizon + 1) // 2
    if horizon_pairs < 3 or 2 * (6 + horizon_pairs) > owner.max_steps:
        return None
    # The issuer reserves this source-scan bound before reading the wake.
    width_bound = (adapter.source.seed.bit_length() * 30103 + 99999) // 100000
    source_work = 5 * width_bound + 384
    if source_work + 4 > max_work:
        raise BlockContextBudgetExceeded("wake source cannot fund its guarded scan")
    available = max_work - source_work
    import os

    grammar_enabled = (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR") == "1"
    )
    issued = issue_five_padded_train(
        adapter,
        scratch_owner,
        physical_ticks=2 * (6 + horizon_pairs),
        mover_supply=grammar_enabled,
    )
    if issued is None:
        return None
    try:
        if type(issued) is FiveMoverWake:
            selected = select_mover_wake_width(
                adapter, scratch_owner, issued, demand, channel, available
            )
            return (
                None
                if selected is None
                else replace(selected, physical_admission_digits=issued.width)
            )
        if type(issued) is not FivePaddedWake:
            return None
        comparison = None
        reserved = 0

        def debit(amount: int) -> None:
            nonlocal reserved
            reserved += amount

        if grammar_enabled:
            comparison = periodic_issued_wake_cone(
                adapter,
                scratch_owner,
                issued,
                horizon_pairs,
                available,
                on_reserve=debit,
            )
        selection_work = available
        if comparison is None:
            selection_work -= reserved
            if selection_work < 4:
                raise BlockContextBudgetExceeded(
                    "wake cone fallback has no comparison budget"
                )
            comparison = _compare_issued_wake_cone(
                adapter,
                scratch_owner,
                horizon_pairs,
                selection_work,
                _issued_wake=issued,
            )
        if comparison is None:
            return None
        selected = _select_verified_wake_cone_pair_width(
            adapter, comparison, demand, channel, selection_work
        )
        # The periodic theorem transports the emitted pair deltas back to
        # this initial source; keep the reported coordinate at generation 0.
        return replace(selected, physical_admission_digits=comparison.source_width)
    finally:
        owner.resource_ledger.release(
            scratch_owner, entries=1, nodes=issued.retained_nodes
        )
