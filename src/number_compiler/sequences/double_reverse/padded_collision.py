"""Checked open-window contacts for the padded 2rev10 chart."""

from __future__ import annotations

from collections.abc import Callable
from typing import Literal, NamedTuple

from number_compiler.arithmetic.automata.padded_contacts import (
    BACKGROUND,
    CLEAR,
    PaddedTrainLaw,
    TrainPositions,
    background_end,
    digit_word,
    matches,
    padded_blocks,
    piece,
    read_padded_band,
    require_padded_word,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .stencil_moore import stencil_cell

_MOVER = digit_word("0792")
_STATION = digit_word("51666648")
_EMITTED_STATION = digit_word("514851485148")
_EMITTER = digit_word("5148")
_EMITTER_HEAD = digit_word("514851483")
_LEFT_EMISSION = digit_word("35148351483")
_RIGHT_EMISSION = digit_word("076920792")
_MIDDLES = tuple(
    map(
        digit_word,
        (
            "40920792",
            "359476920792",
            "3514767076920792",
            "35148370392076920792",
            "351483536181792076920792",
        ),
    )
)


class PaddedContactSource(NamedTuple):
    """Immutable source coordinates, in the original units-first chart."""

    kind: Literal["emitter", "train"]
    phase: int
    mover: int
    station: int
    stations: int


def padded_cell(a: int, b: int, c: int) -> int:
    # The centered stencil is MSD-first. The padded chart is units-first
    # and shifted right by one column for each centered update.
    return stencil_cell(c, b, a)


_TRAIN = PaddedTrainLaw(padded_cell, _MOVER, _STATION, _EMITTED_STATION, 258, 0, 20)


def _emitter_word(cycles: int, phase: int) -> bytes:
    # Used only at bounded certificate-check coordinates.
    return (
        _EMITTER_HEAD
        + _LEFT_EMISSION * cycles
        + _MIDDLES[phase]
        + _RIGHT_EMISSION * cycles
    )


def _check_emitter(ledger: ResourceLedger) -> None:
    require_padded_word(
        padded_blocks(_MOVER + CLEAR * 4, 1, padded_cell, ledger), CLEAR * 4 + _MOVER
    )
    require_padded_word(
        padded_blocks(_EMITTER + CLEAR * 4, 1, padded_cell, ledger), _EMITTER
    )
    require_padded_word(
        padded_blocks(_MOVER + _EMITTER + CLEAR * 20, 5, padded_cell, ledger),
        CLEAR * 4 + _emitter_word(0, 0),
    )
    for phase in range(5):
        extra, following = divmod(phase + 1, 5)
        for cycles in range(3):
            source = _emitter_word(cycles, phase)
            target = _emitter_word(cycles + extra, following)
            require_padded_word(
                padded_blocks(source + CLEAR * 4, 1, padded_cell, ledger), target
            )

        # G² is a stream transducer with four digits of memory on its left.
        # Inserting a full motif after the first copy leaves that memory
        # unchanged after the insertion. The emitted motif must agree at
        # the SAME insertion coordinate in the target. For the right run
        # both coordinates increase by 11 per cycle, so the relative phase
        # is constant. Two source copies suffice to fit both insertions.
        for motif, source_begin, target_begin in (
            (_LEFT_EMISSION, len(_EMITTER_HEAD), len(_EMITTER_HEAD)),
            (
                _RIGHT_EMISSION,
                len(_EMITTER_HEAD) + 2 * len(_LEFT_EMISSION) + len(_MIDDLES[phase]),
                len(_EMITTER_HEAD)
                + (2 + extra) * len(_LEFT_EMISSION)
                + len(_MIDDLES[following]),
            ),
        ):
            offset = source_begin + len(motif) - target_begin
            if not 0 <= offset < (2 + extra) * len(motif):
                raise ArithmeticError("padded emitter insertion leaves its target run")
            emitted = padded_blocks(motif[-4:] + motif, 1, padded_cell, ledger)[
                -len(motif) :
            ]
            phase_offset = offset % len(motif)
            require_padded_word(emitted, motif[phase_offset:] + motif[:phase_offset])


def admit_contact_source(
    digits: tuple[int, ...],
    phase: int,
    mover: int,
    ledger: ResourceLedger,
    scratch_owner: int,
) -> PaddedContactSource | None:
    """Check the complete ordered source, including ends and each train join."""
    lo, hi = 4, len(digits) - 4
    if mover >= hi or digits[mover] != _MOVER[0]:
        return None
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, mover - lo)
    if not matches(digits, mover, _MOVER, hi):
        return None
    station = background_end(digits, mover + 4, hi)
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, station - mover)
    gap = (station - mover - 4) % 4
    if gap not in (0, 2):
        return None
    train = _TRAIN.scan(digits, mover, station, hi, ledger)
    if train is not None:
        with ledger.reservation(scratch_owner, entries=384, nodes=384):
            _TRAIN.verify(ledger)
        return PaddedContactSource("train", phase, *train)
    if gap == 0 and matches(digits, station, _EMITTER, hi):
        after = background_end(digits, station + len(_EMITTER), hi)
        ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, after - station)
        if after == hi:
            with ledger.reservation(scratch_owner, entries=384, nodes=384):
                _check_emitter(ledger)
            return PaddedContactSource("emitter", phase, mover, station, 1)
    return None


def _window_reader(
    source: PaddedContactSource, blocks: int, ledger: ResourceLedger
) -> Callable[[int], int]:
    if source.kind == "train":
        return _TRAIN.reader(
            TrainPositions(source.mover, source.station, source.stations),
            blocks,
            ledger,
        )

    gap = source.station - source.mover - 4
    approach = gap // 4
    if blocks < approach:
        mover = source.mover + 4 * blocks

        def approaching(column: int) -> int:
            if mover <= column < mover + 4:
                return _MOVER[column - mover]
            return piece(_EMITTER, column - source.station)

        return approaching

    elapsed = blocks - approach
    if elapsed < 5:
        inlet = _MOVER + _EMITTER + CLEAR * 20
        early = padded_blocks(inlet, elapsed, padded_cell, ledger)
        return lambda column: piece(early, column - source.station + 4)
    copies, emission_phase = divmod(elapsed - 5, 5)
    middle = _MIDDLES[emission_phase]
    left_end = len(_EMITTER_HEAD) + copies * len(_LEFT_EMISSION)
    right_begin = left_end + len(middle)
    end = right_begin + copies * len(_RIGHT_EMISSION)

    def emitted(column: int) -> int:
        offset = column - source.station
        if offset < len(_EMITTER_HEAD):
            return piece(_EMITTER_HEAD, offset)
        if offset < left_end:
            return _LEFT_EMISSION[(offset - len(_EMITTER_HEAD)) % len(_LEFT_EMISSION)]
        if offset < right_begin:
            return middle[offset - left_end]
        if offset < end:
            return _RIGHT_EMISSION[(offset - right_begin) % len(_RIGHT_EMISSION)]
        return BACKGROUND

    return emitted


def padded_band(
    source: PaddedContactSource,
    pairs: int,
    raw_start: int,
    count: int,
    ledger: ResourceLedger,
) -> tuple[int, ...]:
    """Read the exact open padded chart from its powered contact schedule."""
    blocks, last = divmod(pairs, 2)
    read = _window_reader(source, blocks, ledger)
    return read_padded_band(read, last, raw_start, count, padded_cell, ledger)
