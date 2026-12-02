"""Checked open-window contacts for the padded 2rev10 chart."""

from __future__ import annotations

from collections.abc import Callable
from typing import Literal, NamedTuple

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .stencil_moore import stencil_cell

_BACKGROUND = 3
_CLEAR = b"\x03"
_PITCH = 258
_CYCLE = 131


def _word(text: str) -> bytes:
    return bytes(ord(character) - ord("0") for character in text)


_MOVER = _word("0792")
_STATION = _word("51666648")
_EMITTED_STATION = _word("514851485148")
_EMITTER = _word("5148")
_EMITTER_HEAD = _word("514851483")
_LEFT_EMISSION = _word("35148351483")
_RIGHT_EMISSION = _word("076920792")
_MIDDLES = tuple(
    map(
        _word,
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


def _g(a: int, b: int, c: int) -> int:
    # The centered stencil is MSD-first. The padded chart is units-first
    # and shifted right by one column for each centered update.
    return stencil_cell(c, b, a)


def _sheet(word: bytes, ledger: ResourceLedger) -> bytes:
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_LOCAL_CELLS, len(word))
    return bytes(
        _g(a, b, c)
        for a, b, c in zip(_CLEAR * 2 + word, _CLEAR + word, word, strict=False)
    )


def _blocks(word: bytes, count: int, ledger: ResourceLedger) -> bytes:
    for _ in range(count):
        word = _sheet(_sheet(word, ledger), ledger)
    return word


def _agree(actual: bytes, expected: bytes) -> None:
    if actual != expected.ljust(len(actual), _CLEAR):
        raise ArithmeticError("padded contact law failed its local seam check")


def _emitter_word(cycles: int, phase: int) -> bytes:
    # Used only at bounded certificate-check coordinates.
    return (
        _EMITTER_HEAD
        + _LEFT_EMISSION * cycles
        + _MIDDLES[phase]
        + _RIGHT_EMISSION * cycles
    )


def _check_emitter(ledger: ResourceLedger) -> None:
    _agree(_blocks(_MOVER + _CLEAR * 4, 1, ledger), _CLEAR * 4 + _MOVER)
    _agree(_blocks(_EMITTER + _CLEAR * 4, 1, ledger), _EMITTER)
    _agree(
        _blocks(_MOVER + _EMITTER + _CLEAR * 20, 5, ledger),
        _CLEAR * 4 + _emitter_word(0, 0),
    )
    for phase in range(5):
        extra, following = divmod(phase + 1, 5)
        for cycles in range(3):
            source = _emitter_word(cycles, phase)
            target = _emitter_word(cycles + extra, following)
            _agree(_blocks(source + _CLEAR * 4, 1, ledger), target)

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
            emitted = _blocks(motif[-4:] + motif, 1, ledger)[-len(motif) :]
            phase_offset = offset % len(motif)
            _agree(emitted, motif[phase_offset:] + motif[:phase_offset])


def _check_train(ledger: ResourceLedger) -> None:
    # With at least four clear columns, the two causal windows are
    # disjoint. The phase-two outlet needs one separately checked receding
    # block before it can use the separated transport law.
    for word, shift in ((_MOVER, 4), (_STATION, 0), (_EMITTED_STATION, 0)):
        _agree(_blocks(word + _CLEAR * 4, 1, ledger), _CLEAR * shift + word)
    for gap, delta in ((0, 65), (2, 66)):
        inlet = _MOVER + _CLEAR * gap + _STATION + _CLEAR * 28
        outlet = _CLEAR * (4 + gap) + _EMITTED_STATION + _CLEAR * (4 - gap) + _MOVER
        _agree(_blocks(inlet, 6, ledger), outlet)
        _agree(
            _blocks(outlet + _CLEAR * 4, 1, ledger), outlet[:-4] + _CLEAR * 4 + _MOVER
        )
        remaining = _PITCH - (20 - gap)
        if 6 + remaining // 4 != delta or remaining % 4 != (gap ^ 2):
            raise ArithmeticError("padded train does not close its next contact")


def _clear_end(digits: tuple[int, ...], begin: int, end: int) -> int:
    while begin < end and digits[begin] == _BACKGROUND:
        begin += 1
    return begin


def _matches(digits: tuple[int, ...], at: int, word: bytes, stop: int) -> bool:
    return at + len(word) <= stop and digits[at : at + len(word)] == tuple(word)


def admit_contact_source(
    digits: tuple[int, ...], phase: int, ledger: ResourceLedger, scratch_owner: int
) -> PaddedContactSource | None:
    """Check the complete ordered source, including ends and each train join."""
    lo, hi = 4, len(digits) - 4
    # Do not scan a nonmatching family of strips to find an arbitrary island.
    if lo >= hi or digits[lo] not in (0, _BACKGROUND):
        return None
    mover = _clear_end(digits, lo, hi)
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, mover - lo)
    if not _matches(digits, mover, _MOVER, hi):
        return None
    station = _clear_end(digits, mover + 4, hi)
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, station - mover)
    gap = (station - mover - 4) % 4
    if gap not in (0, 2):
        return None
    if _matches(digits, station, _STATION, hi):
        position = station
        count = 0
        while position < hi and _matches(digits, position, _STATION, hi):
            count += 1
            following = _clear_end(digits, position + len(_STATION), hi)
            ledger.bump(
                keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, following - position
            )
            if following == hi:
                with ledger.reservation(scratch_owner, entries=384, nodes=384):
                    _check_train(ledger)
                return PaddedContactSource("train", phase, mover, station, count)
            if following - position != _PITCH:
                return None
            position = following
    elif gap == 0 and _matches(digits, station, _EMITTER, hi):
        after = _clear_end(digits, station + len(_EMITTER), hi)
        ledger.bump(keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, after - station)
        if after == hi:
            with ledger.reservation(scratch_owner, entries=384, nodes=384):
                _check_emitter(ledger)
            return PaddedContactSource("emitter", phase, mover, station, 1)
    return None


def _piece(word: bytes, offset: int) -> int:
    return word[offset] if 0 <= offset < len(word) else _BACKGROUND


def _window_reader(
    source: PaddedContactSource, blocks: int, ledger: ResourceLedger
) -> Callable[[int], int]:
    gap = source.station - source.mover - 4
    approach, phase = divmod(gap, 4)
    if blocks < approach:
        mover = source.mover + 4 * blocks

        def approaching(column: int) -> int:
            if mover <= column < mover + 4:
                return _MOVER[column - mover]
            station, digit = divmod(column - source.station, _PITCH)
            word = _EMITTER if source.kind == "emitter" else _STATION
            return (
                _piece(word, digit) if 0 <= station < source.stations else _BACKGROUND
            )

        return approaching

    elapsed = blocks - approach
    if source.kind == "emitter":
        if elapsed < 5:
            inlet = _MOVER + _EMITTER + _CLEAR * 20
            early = _blocks(inlet, elapsed, ledger)
            return lambda column: _piece(early, column - source.station + 4)
        copies, emission_phase = divmod(elapsed - 5, 5)
        middle = _MIDDLES[emission_phase]
        left_end = len(_EMITTER_HEAD) + copies * len(_LEFT_EMISSION)
        right_begin = left_end + len(middle)
        end = right_begin + copies * len(_RIGHT_EMISSION)

        def emitted(column: int) -> int:
            offset = column - source.station
            if offset < len(_EMITTER_HEAD):
                return _piece(_EMITTER_HEAD, offset)
            if offset < left_end:
                return _LEFT_EMISSION[
                    (offset - len(_EMITTER_HEAD)) % len(_LEFT_EMISSION)
                ]
            if offset < right_begin:
                return middle[offset - left_end]
            if offset < end:
                return _RIGHT_EMISSION[(offset - right_begin) % len(_RIGHT_EMISSION)]
            return _BACKGROUND

        return emitted

    first_interval = 65 + phase // 2
    pairs, after_pair = divmod(elapsed, _CYCLE)
    contact = min(source.stations - 1, 2 * pairs + int(after_pair >= first_interval))
    age = elapsed - (contact // 2) * _CYCLE - (contact % 2) * first_interval
    position = source.station + _PITCH * contact
    gap_now = phase ^ (2 * (contact % 2))
    inlet_mover = position - 4 - gap_now
    if age < 6:
        transient = _blocks(
            _MOVER + _CLEAR * gap_now + _STATION + _CLEAR * 24, age, ledger
        )
        move_at = inlet_mover
    else:
        transient = b""
        move_at = inlet_mover + 20 + 4 * (age - 6)

    def train(column: int) -> int:
        if age < 6 and inlet_mover <= column < inlet_mover + len(transient):
            return transient[column - inlet_mover]
        if age >= 6 and move_at <= column < move_at + 4:
            return _MOVER[column - move_at]
        index, digit = divmod(column - source.station, _PITCH)
        if 0 <= index < contact or (index == contact and age >= 6):
            return _piece(_EMITTED_STATION, digit)
        if contact < index < source.stations:
            return _piece(_STATION, digit)
        return _BACKGROUND

    return train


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
    if last:
        ledger.bump(keys.REFLECTED_STRIP_CONTACT_LOCAL_CELLS, count)
        return tuple(
            _g(read(i - 2), read(i - 1), read(i))
            for i in range(raw_start, raw_start + count)
        )
    return tuple(read(i) for i in range(raw_start, raw_start + count))
