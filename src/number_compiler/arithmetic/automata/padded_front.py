"""A bounded leading front crossing authenticated stationary packets."""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import NamedTuple

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_contacts import (
    CLEAR,
    background_end,
    digit_word,
    matches,
    padded_sheet,
    piece,
    require_padded_word,
)

_STAIRCASE = digit_word("9876543210")
_WIDTH = len(_STAIRCASE)
_QUIET_PORT = CLEAR * 2
_RETURN_CHECK = 16


class _FrontLeg(NamedTuple):
    begin: int
    end: int | None
    station: int | None
    inlet: bytes
    outlet: bytes
    outlet_after: int


class _RepeatedFront(NamedTuple):
    pitch: int
    entry: int
    period: int
    prefix: _FrontLeg
    crossings: tuple[_FrontLeg, ...]
    gaps: tuple[_FrontLeg, ...]
    tail: _FrontLeg


@dataclass(frozen=True, slots=True)
class PaddedFront:
    """The ordered spatial portals and their composed front transfers."""

    begin: int
    stations: tuple[int, ...]
    legs: tuple[_FrontLeg, ...]
    repeated: _RepeatedFront | None = None


@dataclass(frozen=True, slots=True)
class PaddedFrontLaw:
    cell: Callable[[int, int, int], int]
    station: bytes

    def _step(self, frame: bytes, port: bytes, ledger: ResourceLedger) -> bytes:
        inputs = frame + port
        ledger.bump(keys.REFLECTED_STRIP_FRONT_LOCAL_CELLS, _WIDTH)
        return bytes(
            self.cell(a, b, c)
            for a, b, c in zip(inputs, inputs[1:], inputs[2:], strict=False)
        )

    def _port(self, position: int, pair: int, station: int | None) -> bytes:
        if station is None:
            return _QUIET_PORT
        offset = position + 2 * pair + _WIDTH - station
        return bytes((piece(self.station, offset), piece(self.station, offset + 1)))

    def _leg(
        self,
        position: int,
        begin: int,
        end: int | None,
        station: int | None,
        inlet: bytes,
        ledger: ResourceLedger,
    ) -> _FrontLeg | None:
        length = end - begin if end is not None else _RETURN_CHECK + 1
        if station is None:
            checked = min(length, _RETURN_CHECK)
        else:
            # A station can appear in the two-column port only while it
            # crosses that finite word. The following gap gets its own port.
            checked = length
        frame = inlet
        for elapsed in range(checked):
            following = self._step(
                frame, self._port(position, begin + elapsed, station), ledger
            )
            if station is None and following == frame:
                ledger.bump(keys.REFLECTED_STRIP_FRONT_FIXED_RETURNS)
                return _FrontLeg(begin, end, station, inlet, frame, elapsed)
            frame = following
        if end is None or checked < length:
            return None
        return _FrontLeg(begin, end, station, inlet, frame, checked)

    def _repeat(
        self, begin: int, word: bytes, stations: list[int], ledger: ResourceLedger
    ) -> _RepeatedFront | None:
        """Close a fixed-pitch front using its exact frame and inlet parity."""
        pitch = stations[1] - stations[0]
        if len(stations) < 8 or any(
            right - left != pitch
            for left, right in zip(stations, stations[1:], strict=False)
        ):
            return None
        offset = stations[0] - begin - _WIDTH
        prefix = self._leg(begin, 0, offset // 2, None, word, ledger)
        if prefix is None:
            return None
        frame = prefix.outlet
        seen: dict[tuple[bytes, int], int] = {}
        crossings: list[_FrontLeg] = []
        gaps: list[_FrontLeg] = []
        for index, station in enumerate(stations):
            local = station - begin - _WIDTH
            state = (frame, local % 2)
            if state in seen:
                entry = seen[state]
                period = index - entry
                last = entry + (len(stations) - 1 - entry) % period
                last_cross = crossings[last]
                final_local = stations[-1] - begin - _WIDTH
                final_end = (final_local + len(self.station) + 1) // 2
                tail = self._leg(
                    begin, final_end, None, None, last_cross.outlet, ledger
                )
                if tail is None:
                    return None
                return _RepeatedFront(
                    pitch, entry, period, prefix, tuple(crossings), tuple(gaps), tail
                )
            if index >= 8:
                return None
            seen[state] = index
            enters = local // 2
            leaves = (local + len(self.station) + 1) // 2
            crossing = self._leg(begin, enters, leaves, station, frame, ledger)
            assert crossing is not None
            crossings.append(crossing)
            next_enters = (local + pitch) // 2
            gap = self._leg(begin, leaves, next_enters, None, crossing.outlet, ledger)
            if gap is None:
                return None
            gaps.append(gap)
            frame = gap.outlet
        return None

    def issue(
        self,
        digits: Sequence[int],
        begin: int,
        end: int,
        ledger: ResourceLedger,
        owner: int,
    ) -> PaddedFront | None:
        """Authenticate the staircase, stations, and every clear join."""
        if begin + _WIDTH >= end:
            return None
        word = bytes(digits[begin : begin + _WIDTH])
        if word not in _STAIRCASE + _STAIRCASE:
            return None
        # A leading 3 of the staircase can be absorbed by the caller's
        # clear-prefix scan. Use the earlier, equally exact chart when
        # the rotation ends in the indistinguishable background digit.
        if begin and digits[begin - 1] == CLEAR[0] and word[-1:] == CLEAR:
            begin -= 1
            word = CLEAR + word[:-1]
        first = background_end(digits, begin + _WIDTH, end)
        station_width = len(self.station)
        build_owner = ledger.register("padded-front-build", "temporary_work")
        with LedgerReservation(ledger, build_owner) as reservation:
            reservation.reserve(entries=1, nodes=32)
            stations: list[int] = []
            station = first
            while station < end:
                if not matches(digits, station, self.station, end):
                    return None
                if stations and station - stations[-1] < station_width + 4:
                    return None
                reservation.reserve(nodes=48)
                stations.append(station)
                station = background_end(digits, station + station_width, end)
            if station != end or len(stations) < 2:
                return None
            ledger.bump(keys.REFLECTED_STRIP_FRONT_SOURCE_DIGITS, end - begin)
            # No staircase signal can reach raw columns beyond begin + 2*t + 9
            # at pair t. In this exterior, stationary packets are therefore the
            # exact inlet. Their two-column stencils are disjoint at every step.
            require_padded_word(
                padded_sheet(self.station + _QUIET_PORT, self.cell, ledger),
                self.station,
            )
            repeated = self._repeat(begin, word, stations, ledger)
            if repeated is not None:
                result = PaddedFront(begin, tuple(stations), (), repeated)
                reservation.transfer_to(owner, entries=1, nodes=32 + 48 * len(stations))
                return result
            legs: list[_FrontLeg] = []
            cursor = 0
            for station in stations:
                offset = station - begin - _WIDTH
                enters, leaves = offset // 2, (offset + station_width + 1) // 2
                quiet = self._leg(begin, cursor, enters, None, word, ledger)
                if quiet is None:
                    return None
                crossing = self._leg(
                    begin, enters, leaves, station, quiet.outlet, ledger
                )
                assert crossing is not None
                legs.extend((quiet, crossing))
                cursor, word = leaves, crossing.outlet
            tail = self._leg(begin, cursor, None, None, word, ledger)
            if tail is None:
                return None
            legs.append(tail)
            result = PaddedFront(begin, tuple(stations), tuple(legs))
            reservation.transfer_to(owner, entries=1, nodes=32 + 48 * len(stations))
            return result

    def read(
        self,
        source: PaddedFront,
        pairs: int,
        raw_start: int,
        count: int,
        ledger: ResourceLedger,
    ) -> tuple[int, ...] | None:
        """Read the leading characteristic and exact untouched right portal."""
        front = source.begin + 2 * pairs
        if raw_start < front:
            return None
        repeated = source.repeated
        effective_pairs = pairs
        if repeated is None:
            for leg in source.legs:
                if leg.end is None or pairs < leg.end:
                    break
            else:
                raise ArithmeticError("padded front has no final action")
        else:
            offset = source.stations[0] - source.begin - _WIDTH
            index = (2 * pairs + 1 - offset) // repeated.pitch
            if index < 0:
                leg = repeated.prefix
            elif index >= len(source.stations):
                leg = repeated.tail
            else:
                selected = (
                    index
                    if index < len(repeated.crossings)
                    else (repeated.entry + (index - repeated.entry) % repeated.period)
                )
                local = offset + index * repeated.pitch
                age = pairs - local // 2
                crossing = repeated.crossings[selected]
                assert crossing.end is not None
                leg = (
                    crossing
                    if age < crossing.end - crossing.begin
                    else repeated.gaps[selected]
                )
                effective_pairs = leg.begin + age
                if leg is not crossing:
                    effective_pairs -= crossing.end - crossing.begin
        if effective_pairs - leg.begin >= leg.outlet_after:
            frame = leg.outlet
        else:
            frame = leg.inlet
            for pair in range(leg.begin, effective_pairs):
                port = self._port(source.begin, pair, leg.station)
                frame = self._step(frame, port, ledger)

        def digit(column: int) -> int:
            if column < front + _WIDTH:
                return frame[column - front]
            station = source.stations[max(0, bisect_right(source.stations, column) - 1)]
            return piece(self.station, column - station)

        if count < 32:
            return tuple(
                digit(column) for column in range(raw_start, raw_start + count)
            )

        stop = raw_start + count
        cursor = raw_start
        output = bytearray()
        frame_end = front + _WIDTH
        if cursor < frame_end:
            end = min(stop, frame_end)
            output.extend(frame[cursor - front : end - front])
            cursor = end

        # Outside the leading characteristic each source station is fixed.
        # Traverse the authenticated ordered positions once and copy each
        # intersecting fragment, filling intervening columns with background.
        index = bisect_right(source.stations, cursor) - 1
        index = max(0, index)
        while cursor < stop and index < len(source.stations):
            station = source.stations[index]
            station_end = station + len(self.station)
            if cursor < station:
                end = min(stop, station)
                output.extend(CLEAR * (end - cursor))
                cursor = end
            if cursor < stop and cursor < station_end:
                end = min(stop, station_end)
                output.extend(self.station[cursor - station : end - station])
                cursor = end
            index += 1
        output.extend(CLEAR * (stop - cursor))
        return tuple(output)
