"""Source-certified periodic LT/EQ/GT bank for the 2rev10 T**2 cellular rule.

This is a *temporal* action on two independent oriented digit periods. It is
only authorized for a finite horizon whose complete causal cones lie in exact
periodic patches of the ORIGINAL SLP. The two-cell border supplies the skew
left/right birth clock but never supplies an invented inward carry bit.

An eventual period in the finite periodic machine gives a CONCAT/REPEAT
program of synchronized five-band, F5, threshold carry and conditional
aligned-difference borrow outputs. It does NOT certify an infinite trajectory
when the source's protected halo is finite. No big integer or digit tape is
materialized for guard or powered output.
"""

from __future__ import annotations

from collections.abc import Mapping
from contextlib import ExitStack, nullcontext
from dataclasses import dataclass
from enum import Enum
from math import gcd, lcm
from typing import TypeAlias, cast

from number_compiler.arithmetic.automata.cyclic_word_power import (
    CyclicWordPower,
    canonical_ring,
)
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.automata.word_period import canonical_primitive_rotation
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.decimal_pair_partition import (
    DECIMAL_PAIR_BANDS,
    DecimalPairBand,
    decimal_pair_partition,
)
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.arithmetic.functions.finite_observer import minimize_finite_orbit
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import (
    double_reverse as _double_reverse_keys,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_types import (
    UncertifiedPointedStencilError,
)

from ._temporal_bank_authority import (
    FrozenMap,
    SourceAuthorizedRecord,
    SourceRecordAuthority,
    issue_source_record,
    validate_source_record,
)
from .relative_bank_counts import rail_digit, relative_counts
from .relative_stencil import checked_translation
from .stencil_moore import stencil_cell
from .temporal_hashlife import edge_phase, growth_ports


class TemporalBankChannel(Enum):
    """Typed identities for non-band outputs of the double-reverse bank."""

    F5 = "f5"
    CARRY_LEFT = "carry_left"
    CARRY_RIGHT = "carry_right"
    CARRY_XOR = "carry_xor"
    BORROW_LEFT_0 = "borrow_left_0"
    BORROW_LEFT_1 = "borrow_left_1"
    BORROW_RIGHT_0 = "borrow_right_0"
    BORROW_RIGHT_1 = "borrow_right_1"
    GROWTH_LEFT = "growth_left"
    GROWTH_RIGHT = "growth_right"


BankChannel: TypeAlias = DecimalPairBand | TemporalBankChannel
BANK_CHANNELS: tuple[BankChannel, ...] = (
    *DECIMAL_PAIR_BANDS,
    *tuple(TemporalBankChannel),
)


def bank_channel_name(channel: BankChannel) -> str:
    """Return the established serialized spelling for a typed bank channel."""
    value: object = channel.value
    if type(value) is not str:
        raise TypeError("bank channel identity has no string wire spelling")
    return value


def parse_bank_channel(value: object) -> BankChannel:
    """Parse a wire spelling once at a public observation boundary."""
    if isinstance(value, (DecimalPairBand, TemporalBankChannel)):
        return value
    if type(value) is not str:
        raise ValueError("unknown temporal bank output channel")
    try:
        return DecimalPairBand(value)
    except ValueError:
        try:
            return TemporalBankChannel(value)
        except ValueError as exc:
            raise ValueError("unknown temporal bank output channel") from exc


MAX_PROTECTED_PERIOD = 8
MAX_RELATIVE_PERIOD = 128
MAX_PROTECTED_TEMPORAL_STATES = 4096


class ProtectedPeriodicBankRefused(UncertifiedPointedStencilError):
    """A valid source request lacks a finite protected periodic bank."""


@dataclass(frozen=True, slots=True)
class _Match:
    """Exact Boolean pattern-matching monoid, for all starting phases."""

    length: int
    matches: tuple[bool, ...]

    @classmethod
    def identity(cls, period: int) -> _Match:
        return cls(0, (True,) * period)

    def then(self, other: _Match) -> _Match:
        if len(self.matches) != len(other.matches):
            raise ValueError("incompatible periodic match actions")
        width = len(self.matches)
        return _Match(
            self.length + other.length,
            tuple(
                self.matches[i] and other.matches[(i + self.length) % width]
                for i in range(width)
            ),
        )

    def power(self, count: int) -> _Match:
        if type(count) is not int or count < 0:
            raise ValueError("negative periodic repeat count")
        return binary_power(
            self,
            count,
            identity=self.identity(len(self.matches)),
            compose=lambda first, second: first.then(second),
        ).value


def certified_periodic_region(
    arena: SLPArena,
    root: int,
    lo: int,
    hi: int,
    origin: int,
    pattern: tuple[int, ...],
    *,
    ledger: ResourceLedger | None = None,
    scratch_owner: int | None = None,
) -> bool:
    """Check every digit of [lo,hi) by a complete, non-hashing SLP fold.

    A period is indexed from `origin` rather than the beginning of the source.
    Full REPEAT nodes are processed by binary monoid composition.
    """
    return certified_periodic_regions(
        arena,
        root,
        ((lo, hi, origin, pattern),),
        ledger=ledger,
        scratch_owner=scratch_owner,
    )[0]


def certified_periodic_regions(
    arena: SLPArena,
    root: int,
    regions: tuple[tuple[int, int, int, tuple[int, ...]], ...],
    *,
    ledger: ResourceLedger | None = None,
    scratch_owner: int | None = None,
) -> tuple[bool, ...]:
    """Certify several source halos in one shared SLP summary traversal."""
    if type(regions) is not tuple or not regions:
        raise ValueError("periodic guards require at least one region")
    if type(root) is not int or not 0 <= root < len(arena.nodes):
        raise ValueError("periodic source root is invalid")
    if (ledger is None) != (scratch_owner is None):
        raise ValueError("periodic guard requires both resource handles")
    width = arena.nodes[root].length
    for lo, hi, origin, pattern in regions:
        if (
            type(pattern) is not tuple
            or not pattern
            or len(pattern) > MAX_RELATIVE_PERIOD
            or any(type(d) is not int or not 0 <= d <= 9 for d in pattern)
        ):
            raise ValueError("period must contain 1..128 decimal digits")
        if (
            type(lo) is not int
            or type(hi) is not int
            or type(origin) is not int
            or not 0 <= lo <= hi <= width
        ):
            raise ValueError("periodic halo extends outside the authenticated source")
    bound = len(arena.nodes)
    pattern_cells = sum(len(pattern) for _, _, _, pattern in regions)
    context = (
        nullcontext()
        if ledger is None
        else ledger.reservation(
            cast(int, scratch_owner),
            entries=4 * (bound + 1),
            nodes=(8 + 2 * pattern_cells + 4 * len(regions)) * (bound + 1),
        )
    )
    with context:

        def terminal_summary(symbol: int) -> tuple[_Match, ...]:
            return tuple(
                _Match(1, tuple(symbol == digit for digit in pattern))
                for _, _, _, pattern in regions
            )

        def concatenate_summaries(
            left: tuple[_Match, ...], right: tuple[_Match, ...]
        ) -> tuple[_Match, ...]:
            return tuple(
                first.then(second) for first, second in zip(left, right, strict=True)
            )

        def repeat_summary(child: tuple[_Match, ...], count: int) -> tuple[_Match, ...]:
            return tuple(summary.power(count) for summary in child)

        memo = fold_slp_dag(
            arena,
            root,
            empty_value=tuple(
                _Match.identity(len(pattern)) for _, _, _, pattern in regions
            ),
            terminal_value=terminal_summary,
            concatenate=concatenate_summaries,
            repeat=repeat_summary,
            on_reduce=(
                None
                if ledger is None
                else lambda _node: ledger.bump(
                    _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_GUARD_NODES
                )
            ),
        )
        answer: list[bool] = []
        for index, (lo, hi, origin, pattern) in enumerate(regions):

            def full_value(node: int, _reverse: bool, selected: int = index) -> _Match:
                return memo[node][selected]

            result = fold_slp_interval(
                arena,
                root,
                lo,
                hi,
                identity=_Match.identity(len(pattern)),
                length=lambda node: arena.nodes[node].length,
                full_value=full_value,
                compose=lambda left, right: left.then(right),
                repeat=lambda value, count: value.power(count),
                on_visit=(
                    None
                    if ledger is None
                    else lambda: ledger.bump(
                        _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_INTERVAL_VISITS
                    )
                ),
            )
            answer.append(result.matches[(lo - origin) % len(pattern)])
        return tuple(answer)


@dataclass(frozen=True, slots=True)
class PeriodicBankFrame:
    """Source-derived temporal ports for one symmetric outer-to-inner pair."""

    pair: int
    f5: int
    lt_low: int
    lt_high: int
    eq: int
    gt_low: int
    gt_high: int
    digits: tuple[int, int]
    next_digits: tuple[int, int]
    carry_left: int
    carry_right: int
    carry_xor: int
    borrow_left: tuple[int, int]
    borrow_right: tuple[int, int]
    growth_left: int
    growth_right: int

    def __post_init__(self) -> None:
        projection = decimal_pair_partition(self.pair)
        if self.pair != sum(self.digits):
            raise ValueError("temporal bank pair sum is invalid")
        if projection.masks != (
            self.lt_low,
            self.lt_high,
            self.eq,
            self.gt_low,
            self.gt_high,
        ):
            raise ValueError("LT/EQ/GT bank mask is inconsistent")
        if self.f5 != projection.f5:
            raise ValueError("pair F5 residue is inconsistent")
        if self.carry_xor != (self.carry_left ^ self.carry_right):
            raise ValueError("reflected carry XOR is inconsistent")
        if self.growth_left not in (0, 1) or self.growth_right not in (0, 1):
            raise ValueError("independent birth channels must be Boolean")
        for before, after, response in zip(
            self.digits,
            self.next_digits,
            (self.borrow_left, self.borrow_right),
            strict=True,
        ):
            if response != (int(after < before), int(after < before + 1)):
                raise ValueError("conditional borrow response is inconsistent")

    def scalar(self, channel: BankChannel) -> int:
        """Read one typed semantic output channel."""
        if isinstance(channel, DecimalPairBand):
            return (
                self.lt_low,
                self.lt_high,
                self.eq,
                self.gt_low,
                self.gt_high,
            )[DECIMAL_PAIR_BANDS.index(channel)]
        match channel:
            case TemporalBankChannel.F5:
                return self.f5
            case TemporalBankChannel.CARRY_LEFT:
                return self.carry_left
            case TemporalBankChannel.CARRY_RIGHT:
                return self.carry_right
            case TemporalBankChannel.CARRY_XOR:
                return self.carry_xor
            case TemporalBankChannel.BORROW_LEFT_0:
                return self.borrow_left[0]
            case TemporalBankChannel.BORROW_LEFT_1:
                return self.borrow_left[1]
            case TemporalBankChannel.BORROW_RIGHT_0:
                return self.borrow_right[0]
            case TemporalBankChannel.BORROW_RIGHT_1:
                return self.borrow_right[1]
            case TemporalBankChannel.GROWTH_LEFT:
                return self.growth_left
            case TemporalBankChannel.GROWTH_RIGHT:
                return self.growth_right
        raise TypeError("bank scalar lookup requires a typed channel identity")

    @property
    def growth(self) -> int:
        """Aggregate births for callers; this 0..2 value is not a bit channel."""
        return self.growth_left + self.growth_right


class SourceAuthorizedFrameWindow(SourceAuthorizedRecord):
    """Source-authorized finite frame sequence with one checked index API.

    The concrete records own their source metadata and frame tuple. Keeping
    lookup on that same object prevents a caller from pairing one authority
    record with a foreign frame sequence.
    """

    __slots__ = ()

    frames: tuple[PeriodicBankFrame, ...]

    @property
    def pair_count(self) -> int:
        return len(self.frames)

    def at(self, pair_offset: int) -> PeriodicBankFrame:
        validate_source_record(self)
        if type(pair_offset) is not int or not 0 <= pair_offset < self.pair_count:
            raise IndexError(pair_offset)
        return self.frames[pair_offset]


_PeriodicState: TypeAlias = tuple[tuple[int, ...], tuple[int, ...], int, int, int]


def _bank_frame(
    before: tuple[int, int], after: tuple[int, int], birth_left: int, birth_right: int
) -> PeriodicBankFrame:
    pair = sum(before)
    projection = decimal_pair_partition(pair)
    carries = tuple(int(d >= 5) for d in before)
    return PeriodicBankFrame(
        pair,
        projection.f5,
        *projection.masks,
        before,
        after,
        carries[0],
        carries[1],
        carries[0] ^ carries[1],
        (int(after[0] < before[0]), int(after[0] < before[0] + 1)),
        (int(after[1] < before[1]), int(after[1] < before[1] + 1)),
        birth_left,
        birth_right,
    )


def _stencil_ring(
    word: tuple[int, ...],
    ledger: ResourceLedger | None,
) -> tuple[int, ...]:
    if ledger is not None:
        ledger.bump(
            _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_STENCIL_EVALUATIONS,
            3 * len(word),
        )
    return tuple(
        stencil_cell(word[i - 1], digit, word[(i + 1) % len(word)])
        for i, digit in enumerate(word)
    )


def advance_periodic_state(
    state: _PeriodicState,
    *,
    ledger: ResourceLedger | None = None,
    ring_power: CyclicWordPower | None = None,
) -> tuple[_PeriodicState, PeriodicBankFrame]:
    left, right, offset_left, offset_right, phase = state
    birth_left, birth_right = growth_ports(phase, 1)
    # The right ray moves by R-L in source coordinates.
    skew = birth_right - birth_left
    before = (left[offset_left], right[offset_right])
    if ring_power is not None:
        left_new, next_left_index = ring_power.power(left, offset_left, 0)
        right_new, next_right_index = ring_power.power(right, offset_right + skew, 0)
    else:
        left_new = _stencil_ring(left, ledger)
        right_new = _stencil_ring(right, ledger)
        next_left_index = offset_left
        next_right_index = (offset_right + skew) % len(right)
    after = (left_new[next_left_index], right_new[next_right_index])
    frame = _bank_frame(before, after, birth_left, birth_right)
    return (
        left_new,
        right_new,
        next_left_index,
        next_right_index,
        (phase + 2) % 4,
    ), frame


def _moore_counts(
    frames: tuple[PeriodicBankFrame, ...],
    next_indices: tuple[int, ...],
    *,
    ledger: ResourceLedger | None = None,
) -> dict[str, int]:
    """Output-aware future Moore refinement on the *closed* finite orbit."""
    if len(frames) != len(next_indices):
        raise ValueError("Moore state/transition length mismatch")
    answer: dict[str, int] = {}

    def refinement_work(size: int) -> None:
        if ledger is not None:
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_MOORE_REFINEMENT_SWEEPS
            )
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_MOORE_REFINEMENT_ROUNDS
            )
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_MOORE_STATE_VISITS,
                size,
            )

    for channel in (*BANK_CHANNELS, None):
        labels = tuple(
            (
                frame.digits,
                frame.next_digits,
                tuple(frame.scalar(name) for name in BANK_CHANNELS),
            )
            if channel is None
            else frame.scalar(channel)
            for frame in frames
        )
        if ledger is not None:
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_MOORE_OUTPUT_EVALUATIONS,
                len(frames) * (len(BANK_CHANNELS) if channel is None else 1),
            )
        if ledger is not None:
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_MOORE_CONSTRUCTIONS
            )
        quotient = minimize_finite_orbit(
            next_indices,
            labels,
            max_states=MAX_PROTECTED_TEMPORAL_STATES,
            on_refinement=refinement_work if ledger is not None else None,
        )
        answer["joint" if channel is None else bank_channel_name(channel)] = (
            quotient.class_count
        )
    return answer


@dataclass(frozen=True, slots=True)
class ExactTemporalPairPort:
    """One exact final-time source-bound pair, not an infinite bank period."""

    pair_position: int
    width: int
    physical_prefix: int
    f_steps: int
    digits: tuple[int, int]
    pair: int
    f5: int
    lt_low: int
    lt_high: int
    eq: int
    gt_low: int
    gt_high: int
    carry: tuple[int, int]
    reflected_xor: int

    @classmethod
    def from_digits(
        cls,
        pair_position: int,
        width: int,
        physical_prefix: int,
        f_steps: int,
        left: int,
        right: int,
    ) -> ExactTemporalPairPort:
        if any(type(d) is not int or not 0 <= d <= 9 for d in (left, right)):
            raise ValueError("invalid exact pair digit")
        pair = left + right
        projection = decimal_pair_partition(pair)
        c = (int(left >= 5), int(right >= 5))
        return cls(
            pair_position,
            width,
            physical_prefix,
            f_steps,
            (left, right),
            pair,
            projection.f5,
            *projection.masks,
            c,
            c[0] ^ c[1],
        )


@dataclass(frozen=True, slots=True)
class RelativePairAction:
    """Guarded primitive spatial motifs with a rotation per F=T**2.

    The physical query horizon is deliberately not part of this generator.
    A separate source-issued ProtectedPeriodicBank owns that extent.
    """

    left: tuple[int, ...]
    right: tuple[int, ...]
    left_entry: int
    right_entry: int
    left_shift: int
    right_shift: int
    phase: int
    block_ticks: int = 1

    @property
    def return_multiple(self) -> int:
        return lcm(
            2,
            self.block_ticks * (len(self.left) // gcd(len(self.left), self.left_shift)),
            self.block_ticks
            * (len(self.right) // gcd(len(self.right), self.right_shift)),
        )

    def digits(self, tick: int) -> tuple[int, int]:
        left_births, right_births = growth_ports(self.phase, tick)
        return (
            rail_digit(
                self.left, self.left_entry, self.left_shift, self.block_ticks, tick
            ),
            rail_digit(
                self.right,
                self.right_entry + right_births - left_births,
                self.right_shift,
                self.block_ticks,
                tick,
            ),
        )

    def frame(self, tick: int) -> PeriodicBankFrame:
        return _bank_frame(
            self.digits(tick),
            self.digits(tick + 1),
            *growth_ports((self.phase + 2 * tick) % 4, 1),
        )

    def counts(self, extent: int) -> dict[str, int]:
        return relative_counts(
            self, extent, {bank_channel_name(c): 0 for c in BANK_CHANNELS}
        )


@dataclass(frozen=True, slots=True)
class ProtectedPeriodicBank(SourceAuthorizedRecord):
    """Finite-halo, source-root-specific lasso of exact temporal output frames."""

    pair_position: int
    source_width: int
    phase_in: int
    physical_prefix: int
    f_steps: int
    period: int
    left_region: tuple[int, int]
    right_region: tuple[int, int]
    prefix_frames: tuple[PeriodicBankFrame, ...]
    motif: tuple[PeriodicBankFrame, ...]
    repeat_count: int
    suffix: tuple[PeriodicBankFrame, ...]
    moore_classes: Mapping[str, int] | None
    relative: RelativePairAction | None = None

    def __post_init__(self) -> None:
        if self.moore_classes is not None and not isinstance(
            self.moore_classes, FrozenMap
        ):
            object.__setattr__(self, "moore_classes", FrozenMap(self.moore_classes))

    @property
    def represented_steps(self) -> int:
        validate_source_record(self)
        return self.structural_steps()

    def structural_steps(self) -> int:
        """Compute structural lasso length; this alone grants no source authority."""
        if self.relative is not None:
            return self.f_steps
        return (
            len(self.prefix_frames)
            + len(self.motif) * self.repeat_count
            + len(self.suffix)
        )

    def at(self, tick: int) -> PeriodicBankFrame:
        validate_source_record(self)
        return self._at_trusted(tick)

    def _at_trusted(self, tick: int) -> PeriodicBankFrame:
        """Read a frame after one source-authority check at the API boundary."""
        if type(tick) is not int or not 0 <= tick < self.f_steps:
            raise IndexError(tick)
        if self.relative is not None:
            return self.relative.frame(tick)
        if tick < len(self.prefix_frames):
            return self.prefix_frames[tick]
        tick -= len(self.prefix_frames)
        if self.motif:
            count = len(self.motif) * self.repeat_count
            if tick < count:
                return self.motif[tick % len(self.motif)]
            tick -= count
        return self.suffix[tick]

    def authorized_frames(
        self, start_tick: int, count: int
    ) -> tuple[tuple[PeriodicBankFrame, ...], SourceRecordAuthority]:
        """Validate authority once and read a bounded, source-owned frame window."""
        authority = validate_source_record(self)
        if (
            type(start_tick) is not int
            or type(count) is not int
            or start_tick < 0
            or count < 0
            or start_tick + count > self.f_steps
        ):
            raise IndexError((start_tick, count))
        frames = tuple(
            self._at_trusted(tick) for tick in range(start_tick, start_tick + count)
        )
        return frames, authority

    def counts(
        self,
        *,
        ledger: ResourceLedger | None = None,
        scratch_owner: int | None = None,
    ) -> dict[str, int]:
        validate_source_record(self)
        if (ledger is None) != (scratch_owner is None):
            raise ValueError("relative count resource handles are incomplete")
        if self.relative is not None:
            action = self.relative
            if ledger is None:
                return action.counts(self.f_steps)
            assert scratch_owner is not None
            slots = len(action.left) + len(action.right)
            with ExitStack() as scratch:
                try:
                    scratch.enter_context(
                        ledger.reservation(
                            scratch_owner, nodes=32 + 16 * slots, entries=4 * slots
                        )
                    )
                except BlockContextBudgetExceeded:
                    # Optional support storage cannot expand the query budget.
                    # The old exact weighted period scan holds one frame.
                    count = action.return_multiple
                    copies, tail = divmod(self.f_steps, count)
                    result = {
                        bank_channel_name(channel): 0 for channel in BANK_CHANNELS
                    }
                    for tick in range(count if copies else tail):
                        frame = action.frame(tick)
                        weight = copies + (tick < tail)
                        for channel in BANK_CHANNELS:
                            result[bank_channel_name(channel)] += weight * frame.scalar(
                                channel
                            )
                    return result
                return action.counts(self.f_steps)
        return {
            bank_channel_name(channel): (
                sum(frame.scalar(channel) for frame in self.prefix_frames)
                + self.repeat_count * sum(frame.scalar(channel) for frame in self.motif)
                + sum(frame.scalar(channel) for frame in self.suffix)
            )
            for channel in BANK_CHANNELS
        }


def protected_periodic_bank(
    arena: SLPArena,
    source_root: int,
    phase: int,
    pair_position: int,
    f_steps: int,
    period: int,
    *,
    physical_prefix: int = 0,
    ledger: ResourceLedger | None = None,
    scratch_owner: int | None = None,
) -> ProtectedPeriodicBank:
    """Prove two moving causal halos and pump the exact pair-port automaton.

    Only a periodicity proven across the *entire* original causal region is
    permitted; no sampled GT-high or boundary clock is accepted as a halo.
    The clock handles every left/right cell birth without inventing a seam.
    """
    if type(f_steps) is not int or f_steps < 1:
        raise ValueError("positive two-step temporal duration required")
    if type(period) is not int or not 1 <= period <= MAX_RELATIVE_PERIOD:
        raise ValueError("protected temporal bank requires period 1..128")
    if type(phase) is not int or phase not in range(4):
        raise ValueError("source must have a certified four-phase boundary")
    if type(source_root) is not int or not 0 <= source_root < len(arena.nodes):
        raise ValueError("source root is invalid")
    if type(pair_position) is not int or pair_position < 0:
        raise ValueError("pair position must be nonnegative")
    if type(physical_prefix) is not int or physical_prefix < 0:
        raise ValueError("physical prefix must be nonnegative")
    if (ledger is None) != (scratch_owner is None):
        raise ValueError("protected bank resource handles are incomplete")
    width = arena.nodes[source_root].length
    if (
        width < 5
        or edge_phase(
            (symbol_at(arena, source_root, 0), symbol_at(arena, source_root, 1)),
            (
                symbol_at(arena, source_root, width - 2),
                symbol_at(arena, source_root, width - 1),
            ),
        )
        != phase
    ):
        raise ValueError("periodic bank source has no certified border phase")
    if 2 * pair_position >= width - 1:
        raise ValueError("symmetric bank coordinate must lie before the center")
    left_origin, right_origin = pair_position, width - 1 - pair_position
    # The left ray is fixed in source coordinates, but the reflected ray
    # acquires the skew shift R_D-L_D. Since its per-tick increment is in
    # {-1,0,1}, the left/right extremes of each causal cone are monotone,
    # and their bounds at D cover every earlier temporal port.
    left_growth, right_growth = growth_ports(phase, f_steps)
    skew = right_growth - left_growth
    left_bounds = (left_origin - f_steps, left_origin + f_steps + 1)
    right_bounds = (right_origin + skew - f_steps, right_origin + skew + f_steps + 1)
    if (
        left_bounds[0] < 0
        or right_bounds[0] < 0
        or left_bounds[1] > width
        or right_bounds[1] > width
    ):
        raise ProtectedPeriodicBankRefused("source lacks the protected temporal halo")
    if left_origin + period > width or right_origin + period > width:
        raise ProtectedPeriodicBankRefused(
            "period sampling exceeds the source digit region"
        )
    left_period = tuple(
        symbol_at(arena, source_root, left_origin + i) for i in range(period)
    )
    right_period = tuple(
        symbol_at(arena, source_root, right_origin + i) for i in range(period)
    )
    regions = (
        (*left_bounds, left_origin, left_period),
        (*right_bounds, right_origin, right_period),
    )
    if not all(
        certified_periodic_regions(
            arena,
            source_root,
            regions,
            ledger=ledger,
            scratch_owner=scratch_owner,
        )
    ):
        raise ProtectedPeriodicBankRefused(
            "source periodic halo does not match its GT/EQ/LT bank"
        )

    if period > MAX_PROTECTED_PERIOD:
        # Longer source periods are admitted only by the algebraic return
        # theorem. The legacy discovery bound is not raised.
        context = (
            nullcontext()
            if ledger is None
            else ledger.reservation(
                cast(int, scratch_owner), entries=8 * period, nodes=8 * period
            )
        )
        with context:
            left, left_entry, _ = canonical_primitive_rotation(
                left_period, guard_key=int
            )
            right, right_entry, _ = canonical_primitive_rotation(
                right_period, guard_key=int
            )
            left_return = checked_translation(left, ledger)
            right_return = (
                left_return if left == right else checked_translation(right, ledger)
            )
            if left_return is None or right_return is None:
                raise ProtectedPeriodicBankRefused(
                    "long period lacks a relative-return miter"
                )
            block_ticks = max(left_return[0], right_return[0])
            left_shift = left_return[1] * (block_ticks // left_return[0])
            right_shift = right_return[1] * (block_ticks // right_return[0])
            action = RelativePairAction(
                left,
                right,
                left_entry,
                right_entry,
                left_shift,
                right_shift,
                phase,
                block_ticks,
            )
            result = ProtectedPeriodicBank(
                pair_position,
                width,
                phase,
                physical_prefix,
                f_steps,
                period,
                left_bounds,
                right_bounds,
                (),
                (),
                0,
                (),
                None,
                action,
            )
        issue_source_record(
            result, arena, source_root, source_generation=physical_prefix
        )
        if ledger is not None:
            ledger.bump(_double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_PUBLICATIONS)
            ledger.bump(
                _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_RELATIVE_ACTIONS
            )
        return result

    with ExitStack() as scratch:
        frames: list[PeriodicBankFrame] = []
        seen: dict[_PeriodicState, int] = {}
        left, left_entry = canonical_ring(left_period)
        right, right_entry = canonical_ring(right_period)
        state: _PeriodicState = (left, right, left_entry, right_entry, phase)
        if ledger is None:
            ring_power = CyclicWordPower(lambda word: _stencil_ring(word, None))
        else:
            account = cast(int, scratch_owner)
            ring_power = CyclicWordPower(
                lambda word: _stencil_ring(word, ledger),
                lambda entries, nodes: ledger.reserve(
                    account, entries=entries, nodes=nodes
                ),
                lambda entries, nodes: ledger.release(
                    account, entries=entries, nodes=nodes
                ),
            )
        scratch.callback(ring_power.close)
        repeat_begin: int | None = None
        # A finite horizon may end before a repeat is found. This is still an
        # exact finite protected action, but NOT a universal Moore certificate.
        while len(frames) < f_steps and state not in seen:
            if len(frames) >= MAX_PROTECTED_TEMPORAL_STATES:
                raise ProtectedPeriodicBankRefused(
                    "protected bank exceeds temporal state budget"
                )
            if ledger is not None:
                scratch.enter_context(
                    ledger.reservation(
                        cast(int, scratch_owner),
                        entries=4,
                        nodes=16 + 8 * period,
                    )
                )
            seen[state] = len(frames)
            state, frame = advance_periodic_state(
                state, ledger=ledger, ring_power=ring_power
            )
            frames.append(frame)
            if ledger is not None:
                ledger.bump(
                    _double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_TEMPORAL_STATES
                )
        if state in seen:
            repeat_begin = seen[state]
        if repeat_begin is None:
            result = ProtectedPeriodicBank(
                pair_position,
                width,
                phase,
                physical_prefix,
                f_steps,
                period,
                left_bounds,
                right_bounds,
                tuple(frames),
                (),
                0,
                (),
                None,
            )
        else:
            start = repeat_begin
            cycle = len(frames) - start
            copies, tail = divmod(f_steps - start, cycle)
            next_indices = tuple(
                i + 1 if i + 1 < len(frames) else start for i in range(len(frames))
            )
            frames_tuple = tuple(frames)
            if ledger is not None:
                scratch.enter_context(
                    ledger.reservation(
                        cast(int, scratch_owner),
                        entries=8 * len(frames),
                        nodes=16 * len(frames),
                    )
                )
            result = ProtectedPeriodicBank(
                pair_position,
                width,
                phase,
                physical_prefix,
                f_steps,
                period,
                left_bounds,
                right_bounds,
                tuple(frames[:start]),
                tuple(frames[start:]),
                copies,
                tuple(frames[start : start + tail]),
                _moore_counts(frames_tuple, next_indices, ledger=ledger),
            )
    if result.structural_steps() != f_steps:
        raise AssertionError("pumped bank temporal duration is inconsistent")
    issue_source_record(result, arena, source_root, source_generation=physical_prefix)
    if ledger is not None:
        ledger.bump(_double_reverse_keys.DOUBLE_REVERSE_PERIODIC_BANK_PUBLICATIONS)
    return result


__all__ = [
    "BANK_CHANNELS",
    "BankChannel",
    "MAX_PROTECTED_PERIOD",
    "MAX_PROTECTED_TEMPORAL_STATES",
    "ExactTemporalPairPort",
    "PeriodicBankFrame",
    "ProtectedPeriodicBank",
    "ProtectedPeriodicBankRefused",
    "TemporalBankChannel",
    "bank_channel_name",
    "certified_periodic_region",
    "certified_periodic_regions",
    "parse_bank_channel",
    "protected_periodic_bank",
]
