"""Issue an open 5rev10 train and its independent units-edge clock."""

from __future__ import annotations

import os
from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar, Literal, overload

from number_compiler.arithmetic.automata.padded_contacts import (
    PaddedTrainLaw,
    TrainPositions,
    background_end,
    digit_word,
    matches,
    read_padded_band,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.arithmetic.fields.prefix_channels import (
    GuardPrecision,
    PhysicalPrefixClock,
    PrefixChannel,
    PrefixMarginUnit,
    PrefixSelection,
    select_prefix_channels,
)
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_edge import (
    FIVE_PADDED_EDGE,
    FIVE_PADDED_EDGE_PHASES,
    FIVE_PADDED_LOW_SUFFIX,
    FIVE_PADDED_MOVER,
    FIVE_PADDED_WAKE,
    FivePairedStage,
    five_padded_cell,
    five_padded_origin,
    five_stage_port,
    join_five_stage_ports,
    physical_padded_start,
    verify_padded_edge,
)

if TYPE_CHECKING:
    from .open_staircase import FivePaddedFront
    from .source_adapter import FiveReverseSource, FiveReverseSourceAdapter
    from .staircase_ring import FivePaddedStaircase


_STATION = digit_word("84615")
_TRAIN = PaddedTrainLaw(
    five_padded_cell, FIVE_PADDED_MOVER, _STATION, _STATION, 259, 3, 21
)


@dataclass(frozen=True, slots=True)
class FiveOrderedStageBand:
    """Finite source-bound two-stage observation; not execution authority."""

    source: FiveReverseSource
    pairs: int
    origin: int
    raw_start: int
    stages: tuple[FivePairedStage, ...]


@dataclass(frozen=True, slots=True)
class FivePaddedTrain:
    """A units-first train bound to its literal seed and certified open edges."""

    retained_nodes: ClassVar[int] = 11
    digit_counter: ClassVar[str] = keys.REFLECTED_STRIP_CONTACT_DIGIT_HITS
    band_counter: ClassVar[str] = keys.REFLECTED_STRIP_CONTACT_BAND_HITS
    source: FiveReverseSource
    width: int
    positions: TrainPositions

    def binding(self) -> tuple[object, ...]:
        return self.source, self.width, self.positions

    def read_stages(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> FiveOrderedStageBand | None:
        """Observe the ordered source ports of one admitted two-tick band."""
        raw = physical_padded_start(
            start, count, pairs, self.width, self.positions.mover
        )
        blocks, last = divmod(pairs, 2)
        if raw is None or last != 1:
            return None
        try:
            with ledger.reservation(
                scratch_owner, entries=8 * count + 160, nodes=8 * count + 160
            ):
                read = _TRAIN.reader(self.positions, blocks, ledger)
                stages: list[FivePairedStage] = []
                for position in range(raw, raw + count):
                    a, b, c = read(position - 2), read(position - 1), read(position)
                    stages.append(
                        join_five_stage_ports(
                            five_stage_port(a, b), five_stage_port(b, c)
                        )
                    )
                    ledger.bump(keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS)
                return FiveOrderedStageBand(
                    self.source, pairs, five_padded_origin(pairs), raw, tuple(stages)
                )
        except BlockContextBudgetExceeded:
            return None

    def read(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> tuple[int, ...] | None:
        raw = physical_padded_start(
            start, count, pairs, self.width, self.positions.mover
        )
        if raw is None:
            return None
        try:
            with ledger.reservation(
                scratch_owner, entries=count + 160, nodes=count + 160
            ):
                blocks, last = divmod(pairs, 2)
                read = _TRAIN.reader(self.positions, blocks, ledger)
                return read_padded_band(
                    read, last, raw, count, five_padded_cell, ledger
                )
        except BlockContextBudgetExceeded:
            return None


def wake_selection(clearance: int, pairs: int) -> PrefixSelection:
    return select_prefix_channels(
        (
            PrefixChannel(
                "wake-physical-clearance",
                PrefixMarginUnit.DECIMAL_DIGIT,
                clearance - 1,
                PrefixSafety(-2, -2),
                pairs,
                GuardPrecision.CONSERVATIVE,
            ),
        ),
        pairs,
    )


def wake_remaining_clearance(clearance: int, pairs: int) -> int:
    """Return the odd clear prefix preserved by the admitted wake horizon."""
    capacity = (clearance - 1) // 2
    if clearance < 1 or not 0 <= pairs <= capacity:
        raise ValueError(
            "five-reversal wake physical guard changed: clearance is exhausted"
        )
    return 2 * (capacity - pairs) + 1


@dataclass(frozen=True, slots=True)
class FiveWakeTemporalGuard:
    """Physical faces and finite noncontact of one source-issued wake."""

    source_width: int
    high_digit: int
    first_unproved: int
    crop: int
    output_limit: int
    clock: PhysicalPrefixClock

    def binding(self) -> tuple[object, ...]:
        return (
            self.source_width,
            self.high_digit,
            self.first_unproved,
            self.crop,
            self.output_limit,
            self.clock.ticks_per_copy,
            self.clock.tick_budget,
            self.clock.selection.copies,
            self.clock.selection.channel_limits,
        )

    def validate(self, pairs: int, clearance: int) -> None:
        cycles, phase = divmod(pairs, len(FIVE_PADDED_EDGE_PHASES))
        expected_limit = (
            len(FIVE_PADDED_EDGE_PHASES[phase])
            + cycles * len(FIVE_PADDED_WAKE)
            + wake_remaining_clearance(clearance, pairs)
        )
        if (
            clearance < 1
            or self.source_width <= self.first_unproved
            or not 1 <= self.high_digit <= 9
            or self.first_unproved != len(FIVE_PADDED_EDGE) + clearance
            or self.crop != five_padded_origin(pairs)
            or self.crop >= self.first_unproved
            or self.output_limit != expected_limit
            or self.clock.ticks_per_copy != 2
            or self.clock.selection.copies != pairs
            or self.clock.physical_ticks != 2 * pairs
            or self.clock.physical_ticks > self.clock.tick_budget
            or self.clock.selection != wake_selection(clearance, pairs)
        ):
            raise ValueError("five-reversal wake physical guard changed")


@dataclass(frozen=True, slots=True)
class FivePaddedWake:
    """A source-bound wake with finite physical clearance through one horizon."""

    digit_counter: ClassVar[str] = keys.REFLECTED_STRIP_WAKE_DIGIT_HITS
    band_counter: ClassVar[str] = keys.REFLECTED_STRIP_WAKE_BAND_HITS
    source: FiveReverseSource
    pairs: int
    clearance: int
    guard: FiveWakeTemporalGuard
    native_band: tuple[int, tuple[int, ...]] | None = None

    @property
    def retained_nodes(self) -> int:
        return 12 + (len(self.native_band[1]) if self.native_band is not None else 0)

    def binding(self) -> tuple[object, ...]:
        return (
            self.source,
            self.pairs,
            self.clearance,
            self.guard.binding(),
            self.native_band,
        )

    def read_stages(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> FiveOrderedStageBand | None:
        """Read one ordered pair from the issued finite wake clearance."""
        if pairs != self.pairs:
            raise ValueError("five-reversal wake horizon changed")
        self.guard.validate(pairs, self.clearance)
        if pairs < 1:
            return None
        previous = pairs - 1
        cycles, phase = divmod(previous, len(FIVE_PADDED_EDGE_PHASES))
        edge = FIVE_PADDED_EDGE_PHASES[phase]
        wake_length = cycles * len(FIVE_PADDED_WAKE)
        prior_limit = (
            len(edge) + wake_length + wake_remaining_clearance(self.clearance, previous)
        )
        origin = five_padded_origin(pairs)
        prior_origin = five_padded_origin(previous)
        translated = start + origin - prior_origin
        if start + count > self.guard.output_limit or translated + count > prior_limit:
            return None

        def prior_digit(position: int) -> int:
            if position < 0:
                return 0
            if position < len(edge):
                return edge[position]
            position -= len(edge)
            if position < wake_length:
                return FIVE_PADDED_WAKE[position % len(FIVE_PADDED_WAKE)]
            return 3

        def stage(position: int) -> FivePairedStage:
            left, middle, right = (
                prior_digit(position - 2),
                prior_digit(position - 1),
                prior_digit(position),
            )
            return join_five_stage_ports(
                five_stage_port(left, middle), five_stage_port(middle, right)
            )

        try:
            with ledger.reservation(
                scratch_owner, entries=8 * count + 16, nodes=8 * count + 16
            ):
                stages = tuple(stage(i) for i in range(translated, translated + count))
                ledger.bump(keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS, count)
                return FiveOrderedStageBand(
                    self.source, pairs, origin, start + origin, stages
                )
        except BlockContextBudgetExceeded:
            return None

    def read(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> tuple[int, ...] | None:
        if pairs != self.pairs:
            raise ValueError("five-reversal wake horizon changed")
        self.guard.validate(pairs, self.clearance)
        cycles, phase = divmod(pairs, len(FIVE_PADDED_EDGE_PHASES))
        edge = FIVE_PADDED_EDGE_PHASES[phase]
        wake_length = cycles * len(FIVE_PADDED_WAKE)
        if start + count > self.guard.output_limit:
            return None

        def digit(position: int) -> int:
            if position < len(edge):
                return edge[position]
            position -= len(edge)
            if position < wake_length:
                return FIVE_PADDED_WAKE[position % len(FIVE_PADDED_WAKE)]
            return 3

        try:
            with ledger.reservation(scratch_owner, entries=count, nodes=count):
                if self.native_band is not None and (start, count) == (
                    self.native_band[0],
                    len(self.native_band[1]),
                ):
                    ledger.bump(keys.REFLECTED_STRIP_WAKE_NATIVE_BAND_HITS)
                    return self.native_band[1]
                return tuple(
                    digit(position) for position in range(start, start + count)
                )
        except BlockContextBudgetExceeded:
            return None


@dataclass(frozen=True, slots=True)
class FiveMoverWake:
    """Actual source-bound clear run and finite ordered mover supply."""

    source: FiveReverseSource
    pairs: int
    clearance: int
    blocks: int
    width: int
    retained_nodes: ClassVar[int] = 8

    def binding(self) -> tuple[object, ...]:
        return self.source, self.pairs, self.clearance, self.blocks, self.width


@overload
def issue_five_padded_train(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    wake_request: tuple[int, int] | None = None,
    *,
    physical_ticks: int | None = None,
    mover_supply: Literal[False] = False,
) -> (
    FivePaddedTrain | FivePaddedWake | FivePaddedFront | FivePaddedStaircase | None
): ...


@overload
def issue_five_padded_train(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    wake_request: tuple[int, int] | None = None,
    *,
    physical_ticks: int | None = None,
    mover_supply: bool,
) -> (
    FivePaddedTrain
    | FivePaddedWake
    | FiveMoverWake
    | FivePaddedFront
    | FivePaddedStaircase
    | None
): ...


def issue_five_padded_train(
    adapter: FiveReverseSourceAdapter,
    scratch_owner: int,
    wake_request: tuple[int, int] | None = None,
    *,
    physical_ticks: int | None = None,
    mover_supply: bool = False,
) -> (
    FivePaddedTrain
    | FivePaddedWake
    | FiveMoverWake
    | FivePaddedFront
    | FivePaddedStaircase
    | None
):
    """Scan the original word once and check the local train and trim laws."""
    term, source, ledger = adapter.term, adapter.source, adapter.ledger
    if physical_ticks is None:
        ticks = term.generation
    elif (
        term.generation != 0
        or type(physical_ticks) is not int
        or not 0 <= physical_ticks <= term.max_steps
    ):
        raise ValueError("initial wake horizon does not belong to this owner")
    else:
        ticks = physical_ticks
    width_bound = (source.seed.bit_length() * 30103 + 99999) // 100000
    if (
        ticks < 16
        or ticks % 2
        or width_bound <= ticks + len(FIVE_PADDED_EDGE)
        or source.seed % (10 ** len(FIVE_PADDED_EDGE)) != FIVE_PADDED_LOW_SUFFIX
    ):
        return None
    # The optional native result owns a tuple until it is adopted or discarded.
    output_capacity = (
        wake_request[1]
        if (
            wake_request is not None
            and 1 <= wake_request[1] <= 4096
            and ledger.max_nodes is None
            and ledger.max_cache_entries is None
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE") == "1"
        )
        else 0
    )
    try:
        with ledger.reservation(
            scratch_owner,
            entries=8 + output_capacity,
            nodes=5 * width_bound + 384 + output_capacity,
        ):
            try:
                decimal = str(source.seed)
            except ValueError:
                decimal = None
            packet = None
            if (
                decimal is not None
                and wake_request is not None
                and ledger.max_nodes is None
                and ledger.max_cache_entries is None
                and (3322 * (len(decimal) + ticks) + 999) // 1000 <= term.max_state_bits
            ):
                from .native_wake import native_wake_query

                packet = native_wake_query(decimal, ticks // 2, *wake_request, ledger)
            if packet is None:
                digits = (
                    digit_word(decimal[::-1])
                    if decimal is not None
                    else bytes(iter_digits_lsd(source.seed, 10))
                )
            else:
                digits, _mover, _band, _visits = packet
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_PACKED_DIGITS, len(digits))
            # Every physical step adds at most one digit. The integral
            # envelope bounds each intermediate row as well as the endpoint.
            if (3322 * (len(digits) + ticks) + 999) // 1000 > term.max_state_bits:
                return None
            end = len(digits) - 1
            if not matches(digits, 0, FIVE_PADDED_EDGE, end):
                return None
            native_band = None
            if packet is None:
                mover = background_end(digits, len(FIVE_PADDED_EDGE), end)
            else:
                _digits, mover, native_band, visits = packet
                ledger.bump(keys.REFLECTED_STRIP_WAKE_NATIVE_CALLS)
                ledger.bump(keys.REFLECTED_STRIP_WAKE_NATIVE_SOURCE_DIGITS, visits)
                ledger.bump(keys.REFLECTED_STRIP_WAKE_NATIVE_DECIMAL_DIGITS, visits)
                if native_band is not None:
                    ledger.bump(
                        keys.REFLECTED_STRIP_WAKE_NATIVE_OUTPUT_DIGITS, len(native_band)
                    )
                    ledger.bump(
                        keys.REFLECTED_STRIP_WAKE_NATIVE_CHECK_DIGITS, len(native_band)
                    )
            if mover <= five_padded_origin(ticks // 2):
                return None
            if not matches(digits, mover, FIVE_PADDED_MOVER, end):
                from number_compiler.arithmetic.automata.staircase_ring import (
                    admit_staircase_slice,
                    bounded_ring_terminal,
                )

                from .open_staircase import issue_five_open_staircase
                from .staircase_ring import FivePaddedStaircase

                staircase = admit_staircase_slice(digits, mover, end, 0, ledger)
                if staircase is not None:
                    pairs = ticks // 2
                    word = bounded_ring_terminal(
                        -pairs, ledger, inverse_checkpoint=True
                    )
                    if word is None:
                        return None
                    verify_padded_edge(ledger)
                    ring = FivePaddedStaircase(
                        source, len(digits), mover, staircase, pairs, word
                    )
                    ledger.reserve(scratch_owner, entries=1, nodes=ring.retained_nodes)
                    return ring

                front = issue_five_open_staircase(
                    source, digits, mover, end, ledger, scratch_owner
                )
                if front is not None:
                    try:
                        verify_padded_edge(ledger)
                    except BaseException:
                        ledger.release(
                            scratch_owner, entries=1, nodes=front.retained_nodes
                        )
                        raise
                    ledger.bump(keys.REFLECTED_STRIP_FRONT_SOURCE_DIGITS, mover)
                    ledger.bump(keys.REFLECTED_STRIP_FRONT_ADMISSIONS)
                    return front
                pairs = ticks // 2
                clearance = mover - len(FIVE_PADDED_EDGE)
                if (
                    clearance >= 1
                    and ledger.max_nodes is None
                    and ledger.max_cache_entries is None
                ):
                    selection = wake_selection(clearance, pairs)
                    if selection.copies != pairs:
                        return None
                    clock = PhysicalPrefixClock(selection, 2, term.max_steps)
                    phase = pairs % len(FIVE_PADDED_EDGE_PHASES)
                    guard = FiveWakeTemporalGuard(
                        len(digits),
                        digits[-1],
                        mover,
                        five_padded_origin(pairs),
                        len(FIVE_PADDED_EDGE_PHASES[phase])
                        + (pairs // len(FIVE_PADDED_EDGE_PHASES))
                        * len(FIVE_PADDED_WAKE)
                        + wake_remaining_clearance(clearance, pairs),
                        clock,
                    )
                    guard.validate(pairs, clearance)
                    verify_padded_edge(ledger)
                    cached_band = (
                        (wake_request[0], native_band)
                        if (wake_request is not None and native_band is not None)
                        else None
                    )
                    wake = FivePaddedWake(source, pairs, clearance, guard, cached_band)
                    ledger.reserve(scratch_owner, entries=1, nodes=wake.retained_nodes)
                    ledger.bump(keys.REFLECTED_STRIP_WAKE_SOURCE_DIGITS, mover)
                    ledger.bump(keys.REFLECTED_STRIP_WAKE_ADMISSIONS)
                    return wake
                return None
            if mover_supply is True:
                pairs = ticks // 2
                clearance = mover - len(FIVE_PADDED_EDGE)
                position = mover
                blocks = 0
                while blocks < pairs and matches(
                    digits, position, FIVE_PADDED_MOVER, end
                ):
                    position += len(FIVE_PADDED_MOVER)
                    blocks += 1
                if (
                    clearance >= 3
                    and clearance % 2 == 1
                    and blocks >= 1
                    and (
                        pairs - len(FIVE_PADDED_EDGE_PHASES) <= blocks <= pairs
                        or blocks >= len(FIVE_PADDED_EDGE_PHASES)
                    )
                ):
                    ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, position)
                    verify_padded_edge(ledger)
                    supplied = FiveMoverWake(
                        source, pairs, clearance, blocks, len(digits)
                    )
                    ledger.reserve(
                        scratch_owner, entries=1, nodes=supplied.retained_nodes
                    )
                    return supplied
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, mover)
            station = background_end(digits, mover + len(FIVE_PADDED_MOVER), end)
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, station - mover)
            if (station - mover - len(FIVE_PADDED_MOVER)) % 4 not in (0, 2):
                return None
            positions = _TRAIN.scan(digits, mover, station, end, ledger)
            if positions is None:
                return None
            verify_padded_edge(ledger)
            _TRAIN.verify(ledger)
            ledger.reserve(
                scratch_owner, entries=1, nodes=FivePaddedTrain.retained_nodes
            )
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_ADMISSIONS)
            return FivePaddedTrain(source, len(digits), positions)
    except BlockContextBudgetExceeded:
        return None
