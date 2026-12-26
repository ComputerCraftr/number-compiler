"""Open, ordered packet trains in a left-causal decimal chart."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from typing import NamedTuple

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

BACKGROUND = 3
CLEAR = b"\x03"
_CONTACT_BLOCKS = 6


def digit_word(text: str) -> bytes:
    return bytes(ord(character) - ord("0") for character in text)


def padded_sheet(
    word: bytes,
    cell: Callable[[int, int, int], int],
    ledger: ResourceLedger,
    *,
    exterior: int = BACKGROUND,
) -> bytes:
    ledger.bump(keys.REFLECTED_STRIP_CONTACT_LOCAL_CELLS, len(word))
    inlet = bytes((exterior,))
    return bytes(
        cell(a, b, c)
        for a, b, c in zip(inlet * 2 + word, inlet + word, word, strict=False)
    )


def padded_blocks(
    word: bytes,
    count: int,
    cell: Callable[[int, int, int], int],
    ledger: ResourceLedger,
) -> bytes:
    for _ in range(count):
        word = padded_sheet(padded_sheet(word, cell, ledger), cell, ledger)
    return word


def require_padded_word(actual: bytes, expected: bytes) -> None:
    if actual != expected.ljust(len(actual), CLEAR):
        raise ArithmeticError("padded contact law failed its local seam check")


def background_end(digits: Sequence[int], begin: int, end: int) -> int:
    while begin < end and digits[begin] == BACKGROUND:
        begin += 1
    return begin


def matches(digits: Sequence[int], at: int, word: bytes, stop: int) -> bool:
    return at + len(word) <= stop and bytes(digits[at : at + len(word)]) == word


def piece(word: bytes, offset: int) -> int:
    return word[offset] if 0 <= offset < len(word) else BACKGROUND


class TrainPositions(NamedTuple):
    mover: int
    station: int
    stations: int


@dataclass(frozen=True, slots=True)
class PaddedTrainLaw:
    cell: Callable[[int, int, int], int]
    mover: bytes
    station: bytes
    emitted: bytes
    pitch: int
    station_shift: int
    mover_shift: int

    def remaining(self, gap: int) -> int:
        # Distance from the outgoing right-exclusive mover to the next station.
        return self.pitch - self.mover_shift + gap

    def interval(self, gap: int) -> int:
        return _CONTACT_BLOCKS + self.remaining(gap) // 4

    def verify(self, ledger: ResourceLedger) -> None:
        """Check isolated transport, both contact receivers, and the next gap."""
        for word, shift in ((self.mover, 4), (self.station, 0), (self.emitted, 0)):
            require_padded_word(
                padded_blocks(word + CLEAR * 4, 1, self.cell, ledger),
                CLEAR * shift + word,
            )
        for gap in (0, 2):
            station_at = len(self.mover) + gap
            receiver = station_at + self.station_shift
            clearance = self.mover_shift - receiver - len(self.emitted)
            inlet = self.mover + CLEAR * gap + self.station + CLEAR * 28
            if (
                clearance < 0
                or self.pitch <= len(inlet) + self.station_shift
                or self.remaining(gap) < 4
                or self.remaining(gap) % 4 != (gap ^ 2)
            ):
                raise ArithmeticError("padded train does not close its next contact")
            outlet = CLEAR * receiver + self.emitted + CLEAR * clearance + self.mover
            require_padded_word(
                padded_blocks(inlet, _CONTACT_BLOCKS, self.cell, ledger), outlet
            )
            # After one receding block there are at least four clear
            # columns. Until the next approach reaches its gap below four,
            # the four-input lookback cannot couple the isolated packets.
            require_padded_word(
                padded_blocks(outlet + CLEAR * 4, 1, self.cell, ledger),
                outlet[: -len(self.mover)] + CLEAR * 4 + self.mover,
            )

    def scan(
        self,
        digits: Sequence[int],
        mover: int,
        station: int,
        end: int,
        ledger: ResourceLedger,
    ) -> TrainPositions | None:
        """Check every station and the entire clear tail at the fixed pitch."""
        position = station
        count = 0
        while position < end and matches(digits, position, self.station, end):
            count += 1
            following = background_end(digits, position + len(self.station), end)
            ledger.bump(
                keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, following - position
            )
            if following == end:
                return TrainPositions(mover, station, count)
            if following - position != self.pitch:
                return None
            position = following
        return None

    def reader(
        self, source: TrainPositions, blocks: int, ledger: ResourceLedger
    ) -> Callable[[int], int]:
        gap = source.station - source.mover - len(self.mover)
        approach, phase = divmod(gap, 4)
        if blocks < approach:
            move_at = source.mover + 4 * blocks
            contacted = -1
            age = _CONTACT_BLOCKS
            transient = b""
            inlet_mover = move_at
        else:
            elapsed = blocks - approach
            first_interval = self.interval(phase)
            cycle = first_interval + self.interval(phase ^ 2)
            pairs, after_pair = divmod(elapsed, cycle)
            contacted = min(
                source.stations - 1, 2 * pairs + int(after_pair >= first_interval)
            )
            age = elapsed - (contacted // 2) * cycle - (contacted % 2) * first_interval
            position = source.station + self.pitch * contacted
            gap_now = phase ^ (2 * (contacted % 2))
            inlet_mover = position - len(self.mover) - gap_now
            if age < _CONTACT_BLOCKS:
                transient = padded_blocks(
                    self.mover + CLEAR * gap_now + self.station + CLEAR * 24,
                    age,
                    self.cell,
                    ledger,
                )
                move_at = inlet_mover
            else:
                transient = b""
                move_at = inlet_mover + self.mover_shift + 4 * (age - _CONTACT_BLOCKS)

        emitted_count = contacted + int(age >= _CONTACT_BLOCKS)

        def read(column: int) -> int:
            if inlet_mover <= column < inlet_mover + len(transient):
                return transient[column - inlet_mover]
            if not transient and move_at <= column < move_at + len(self.mover):
                return self.mover[column - move_at]
            index, digit = divmod(column - source.station, self.pitch)
            if 0 <= index < emitted_count:
                return piece(self.emitted, digit - self.station_shift)
            if contacted < index < source.stations:
                return piece(self.station, digit)
            return BACKGROUND

        return read


def read_padded_band(
    read: Callable[[int], int],
    last: int,
    begin: int,
    count: int,
    cell: Callable[[int, int, int], int],
    ledger: ResourceLedger,
) -> tuple[int, ...]:
    """Read an ordered band from a stable source-owned padded chart."""
    if last:
        ledger.bump(keys.REFLECTED_STRIP_CONTACT_LOCAL_CELLS, count)
        if count == 0:
            return ()

        def ordered_cells() -> Iterator[int]:
            left, middle = read(begin - 2), read(begin - 1)
            for position in range(begin, begin + count):
                right = read(position)
                yield cell(left, middle, right)
                left, middle = middle, right

        return tuple(ordered_cells())
    return tuple(read(i) for i in range(begin, begin + count))
