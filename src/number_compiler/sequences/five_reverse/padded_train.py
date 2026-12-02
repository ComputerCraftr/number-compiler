"""Issue an open 5rev10 train and its independent units-edge clock."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from number_compiler.arithmetic.automata.padded_contacts import (
    CLEAR,
    PaddedTrainLaw,
    TrainPositions,
    background_end,
    digit_word,
    matches,
    padded_sheet,
    read_padded_band,
    require_padded_word,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSource, FiveReverseSourceAdapter


def _reflected_digit(left: int, here: int) -> int:
    return 5 * (left % 2) + here // 2


def _cell(a: int, b: int, c: int) -> int:
    return 5 * (_reflected_digit(b, c) % 2) + _reflected_digit(a, b) // 2


_MOVER = digit_word("2970")
_STATION = digit_word("84615")
_TRAIN = PaddedTrainLaw(_cell, _MOVER, _STATION, _STATION, 259, 3, 21)
_EDGE = tuple(
    map(
        digit_word,
        (
            "512966670",
            "06232966670",
            "565032966670",
            "01467032966670",
            "58667032966670",
            "0696667032966670",
        ),
    )
)
_WAKE = digit_word("32966670")
_TRIM = (0, 1, 0, 2, 0, 1)
_ORIGINS = (0, 0, 1, 1, 3, 3)
_LOW_SUFFIX = 76_669_215  # The decimal value of the first units-first edge.


def _verify_edge(ledger: ResourceLedger) -> None:
    """Check the normalized left boundary, including its repeated wake seam."""
    for phase, (before, shift) in enumerate(zip(_EDGE, _TRIM, strict=True)):
        wraps, phase_after = divmod(phase + 1, len(_EDGE))
        after = _EDGE[phase_after]
        if _ORIGINS[phase] + shift != _ORIGINS[phase_after] + 4 * wraps:
            raise ArithmeticError("five-reversal units-edge clock does not close")
        inlet = bytes((0,)) + before[: shift + 1]
        reflected = tuple(
            _reflected_digit(a, b) for a, b in zip(inlet, inlet[1:], strict=False)
        )
        if any(reflected[:-1]) or not reflected[-1]:
            raise ArithmeticError("five-reversal units edge lost its actual trim")
        for repeats in (0, 1):
            source = before + _WAKE * repeats + CLEAR * 4
            receiver = bytes(shift) + after + _WAKE * (repeats + wraps)
            require_padded_word(
                padded_sheet(source, _cell, ledger, exterior=0), receiver
            )
        # After a nonempty wake, inserting a full motif preserves the
        # two previous digits needed by the stencil. The receiving insertion
        # lies inside its final motif, two columns before the old wake end.
        position = len(before) + len(_WAKE) - shift
        tail_begin = len(after) + wraps * len(_WAKE)
        if position != tail_begin + len(_WAKE) - 2:
            raise ArithmeticError("five-reversal wake insertion changes phase")
    require_padded_word(
        padded_sheet(_WAKE[-2:] + _WAKE, _cell, ledger)[-len(_WAKE) :],
        _WAKE[-2:] + _WAKE[:-2],
    )


def _low_origin(pairs: int) -> int:
    cycles, phase = divmod(pairs, len(_EDGE))
    return 4 * cycles + _ORIGINS[phase]


@dataclass(frozen=True, slots=True)
class FivePaddedTrain:
    """A units-first train bound to its literal seed and certified open edges."""

    retained_nodes: ClassVar[int] = 7
    source: FiveReverseSource
    width: int
    positions: TrainPositions

    def read(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> tuple[int, ...] | None:
        origin = _low_origin(pairs)
        raw = start + origin
        # Each centered pair is left-causal in this padded chart. The true
        # units boundary can consult only the original columns up to origin,
        # still before the mover. The receiving cone stays outside both caps.
        if (
            origin >= self.positions.mover
            or raw - 2 * pairs < len(_EDGE[0])
            or raw + count > self.width - 1
        ):
            return None
        # The rightmost raw column cannot retreat under a pair. An odd
        # leading digit gives reflected digit 5 at the old high end. For an
        # even leading digit the preceding reflected digit is nonzero and
        # either emits a carry or is 1 and gives a nonzero digit in place.
        try:
            with ledger.reservation(
                scratch_owner, entries=count + 160, nodes=count + 160
            ):
                blocks, last = divmod(pairs, 2)
                read = _TRAIN.reader(self.positions, blocks, ledger)
                return read_padded_band(read, last, raw, count, _cell, ledger)
        except BlockContextBudgetExceeded:
            return None


def issue_five_padded_train(
    adapter: FiveReverseSourceAdapter, scratch_owner: int
) -> FivePaddedTrain | None:
    """Scan the original word once and check the local train and trim laws."""
    term, source, ledger = adapter.term, adapter.source, adapter.ledger
    ticks = term.generation
    width_bound = (source.seed.bit_length() * 30103 + 99999) // 100000
    if (
        ticks < 16
        or ticks % 2
        or width_bound <= ticks + len(_EDGE[0])
        or source.seed % (10 ** len(_EDGE[0])) != _LOW_SUFFIX
    ):
        return None
    try:
        with ledger.reservation(scratch_owner, entries=8, nodes=5 * width_bound + 384):
            try:
                digits = digit_word(str(source.seed)[::-1])
            except ValueError:
                digits = bytes(iter_digits_lsd(source.seed, 10))
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_PACKED_DIGITS, len(digits))
            # Every physical step adds at most one digit. The integral
            # envelope bounds each intermediate row as well as the endpoint.
            if (3322 * (len(digits) + ticks) + 999) // 1000 > term.max_state_bits:
                return None
            end = len(digits) - 1
            if not matches(digits, 0, _EDGE[0], end):
                return None
            mover = background_end(digits, len(_EDGE[0]), end)
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, mover)
            if mover <= _low_origin(ticks // 2) or not matches(
                digits, mover, _MOVER, end
            ):
                return None
            station = background_end(digits, mover + len(_MOVER), end)
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, station - mover)
            if (station - mover - len(_MOVER)) % 4 not in (0, 2):
                return None
            positions = _TRAIN.scan(digits, mover, station, end, ledger)
            if positions is None:
                return None
            _verify_edge(ledger)
            _TRAIN.verify(ledger)
            ledger.reserve(
                scratch_owner, entries=1, nodes=FivePaddedTrain.retained_nodes
            )
            ledger.bump(keys.REFLECTED_STRIP_CONTACT_ADMISSIONS)
            return FivePaddedTrain(source, len(digits), positions)
    except BlockContextBudgetExceeded:
        return None
