"""A bounded leading front crossing authenticated stationary packets."""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from itertools import accumulate, cycle, pairwise
from typing import NamedTuple

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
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
from .padded_fixed_train import fixed_train_geometry
from .padded_front_graph import (
    FrontGeometryBuilder,
    FrontGraph,
    UnclosedFront,
    compile_front_graph,
)
from .slp_interval import SLPNodeArena, fold_slp_dag
from .slp_walks import symbol_at

_STAIRCASE = digit_word("9876543210")
_WIDTH = len(_STAIRCASE)
_QUIET_PORT = CLEAR * 2
_RETURN_CHECK = 16
_MIN_REPEAT_STATIONS = 8
_DIRECT_SMALL_STATIONS = 12
_FIVE_STATION = digit_word("84615")
_MAX_PITCH_PERIOD = 4
_FIXED_CLOSURE_STATES = 8
_PATTERN_CLOSURE_STATES = 12


class _FrontLeg(NamedTuple):
    begin: int
    end: int | None
    station: int | None
    inlet: bytes
    outlet: bytes
    outlet_after: int


class _RepeatedFront(NamedTuple):
    fixed_pitch: int | None
    entry: int
    period: int
    prefix: _FrontLeg
    crossings: tuple[_FrontLeg, ...]
    gaps: tuple[_FrontLeg, ...]
    tail: _FrontLeg


@dataclass(frozen=True, slots=True)
class _PitchStations:
    """The exact ordered positions of an authenticated finite pitch word."""

    first: int
    offsets: tuple[int, ...]
    stride: int
    count: int

    def binding(self) -> tuple[int, tuple[int, ...], int, int]:
        return self.first, self.offsets, self.stride, self.count

    def __len__(self) -> int:
        return self.count

    def __getitem__(self, index: int) -> int:
        if index < 0:
            index += self.count
        if not 0 <= index < self.count:
            raise IndexError(index)
        copies, phase = divmod(index, len(self.offsets))
        return self.first + copies * self.stride + self.offsets[phase]

    def at_or_before(self, column: int) -> int:
        if column < self.first:
            return -1
        copies, offset = divmod(column - self.first, self.stride)
        position = copies * len(self.offsets) + bisect_right(self.offsets, offset) - 1
        return min(position, self.count - 1)


def _pitch_word(stations: list[int]) -> tuple[int, ...] | None:
    if len(stations) < _MIN_REPEAT_STATIONS:
        return None
    pitch = stations[1] - stations[0]
    if all(right - left == pitch for left, right in pairwise(stations)):
        return (pitch,)

    # Repetition of the complete finite gap word, including a partial last copy.
    max_period = min(_MAX_PITCH_PERIOD, (len(stations) - 1) // 3)
    for period in range(2, max_period + 1):
        pitches = tuple(stations[i + 1] - stations[i] for i in range(period))
        if all(
            right - left == expected
            for (left, right), expected in zip(
                pairwise(stations), cycle(pitches), strict=False
            )
        ):
            return pitches
    return None


@dataclass(frozen=True, slots=True)
class PaddedFront:
    """The ordered spatial portals and their composed front transfers."""

    begin: int
    stations: tuple[int, ...] | _PitchStations | FrontGraph
    legs: tuple[_FrontLeg, ...]
    repeated: _RepeatedFront | None = None

    def binding(self) -> tuple[object, ...]:
        stations = self.stations
        geometry = (
            stations.binding()
            if isinstance(stations, (_PitchStations, FrontGraph))
            else stations
        )
        return self.begin, geometry, self.legs, self.repeated

    @property
    def station_count(self) -> int:
        stations = self.stations
        return (
            stations.count
            if isinstance(stations, (_PitchStations, FrontGraph))
            else len(stations)
        )

    @property
    def retained_nodes(self) -> int:
        if isinstance(self.stations, FrontGraph):
            return self.stations.retained_nodes
        if isinstance(self.stations, _PitchStations) and self.repeated is not None:
            return (
                32 + 4 * len(self.stations.offsets) + 48 * len(self.repeated.crossings)
            )
        return 32 + 48 * self.station_count

    def station_at_or_before(self, column: int) -> int:
        if isinstance(self.stations, (_PitchStations, FrontGraph)):
            return self.stations.at_or_before(column)
        return bisect_right(self.stations, column) - 1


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
        self,
        begin: int,
        word: bytes,
        stations: list[int] | _PitchStations,
        pitches: tuple[int, ...],
        ledger: ResourceLedger,
    ) -> _RepeatedFront | None:
        """Close the exact frame, entry parity, and phase of the issued pitch word."""
        fixed = len(pitches) == 1
        state_limit = _FIXED_CLOSURE_STATES if fixed else _PATTERN_CLOSURE_STATES
        offset = stations[0] - begin - _WIDTH
        prefix = self._leg(begin, 0, offset // 2, None, word, ledger)
        if prefix is None:
            return None
        frame = prefix.outlet
        seen: dict[tuple[bytes, int, int], int] = {}
        crossings: list[_FrontLeg] = []
        gaps: list[_FrontLeg] = []
        count = (
            stations.count
            if isinstance(stations, (_PitchStations, FrontGraph))
            else len(stations)
        )
        for index in range(count):
            station = stations[index]
            local = station - begin - _WIDTH
            phase = index % len(pitches)
            state = (frame, local % 2, phase)
            if state in seen:
                entry = seen[state]
                period = index - entry
                last = entry + (count - 1 - entry) % period
                last_cross = crossings[last]
                final_local = stations[-1] - begin - _WIDTH
                final_end = (final_local + len(self.station) + 1) // 2
                tail = self._leg(
                    begin, final_end, None, None, last_cross.outlet, ledger
                )
                if tail is None:
                    return None
                return _RepeatedFront(
                    pitches[0] if fixed else None,
                    entry,
                    period,
                    prefix,
                    tuple(crossings),
                    tuple(gaps),
                    tail,
                )
            if index >= state_limit or index == count - 1:
                return None
            seen[state] = index
            enters = local // 2
            leaves = (local + len(self.station) + 1) // 2
            crossing = self._leg(begin, enters, leaves, station, frame, ledger)
            assert crossing is not None
            crossings.append(crossing)
            next_enters = (local + pitches[phase]) // 2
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
        *,
        packed_source: tuple[int, int] | None = None,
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
        if packed_source is not None:
            source, interior_begin = packed_source
            try:
                with LedgerReservation(ledger, build_owner) as scratch:
                    fixed = fixed_train_geometry(
                        digits,
                        source,
                        begin,
                        word,
                        first,
                        end,
                        self.station,
                        scratch,
                        interior_begin=interior_begin,
                        min_stations=_MIN_REPEAT_STATIONS,
                    )
                if fixed is not None and not (
                    self.station == _FIVE_STATION and fixed[1] <= _DIRECT_SMALL_STATIONS
                ):
                    pitch, count = fixed
                    fixed_positions = _PitchStations(first, (0,), pitch, count)
                    with LedgerReservation(ledger, build_owner) as reservation:
                        reservation.reserve(
                            entries=1, nodes=36 + 48 * _FIXED_CLOSURE_STATES
                        )
                        action = self._repeat(
                            begin, word, fixed_positions, (pitch,), ledger
                        )
                        if action is not None:
                            result = PaddedFront(begin, fixed_positions, (), action)
                            reservation.transfer_to(
                                owner, entries=1, nodes=result.retained_nodes
                            )
                            ledger.bump(keys.REFLECTED_STRIP_FRONT_FIXED_TRAIN_ISSUES)
                            return result
            except BlockContextBudgetExceeded:
                # The arithmetic check is optional. The literal scanner still
                # owns admission under the original budget.
                pass
        with LedgerReservation(ledger, build_owner) as reservation:
            reservation.reserve(entries=1, nodes=32)
            stations: list[int] = []
            station = first
            while station < end:
                if not matches(digits, station, self.station, end):
                    return None
                if stations and station - stations[-1] < station_width + 4:
                    return None
                reservation.reserve(nodes=1)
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
            direct = (
                self.station == _FIVE_STATION
                and len(stations) <= _DIRECT_SMALL_STATIONS
            )
            pitches = None if direct else _pitch_word(stations)
            if pitches is not None:
                limit = (
                    _FIXED_CLOSURE_STATES
                    if len(pitches) == 1
                    else _PATTERN_CLOSURE_STATES
                )
                with LedgerReservation(ledger, build_owner) as repeat_work:
                    repeat_work.reserve(
                        nodes=32 + 4 * len(pitches) + 48 * min(len(stations), limit)
                    )
                    repeated = self._repeat(begin, word, stations, pitches, ledger)
                    if repeated is not None:
                        offsets = tuple(accumulate(pitches, initial=0))
                        positions = _PitchStations(
                            stations[0], offsets[:-1], offsets[-1], len(stations)
                        )
                        result = PaddedFront(begin, positions, (), repeated)
                        reservation.transfer_to(owner, entries=1)
                        repeat_work.transfer_to(owner, nodes=result.retained_nodes)
                        return result
            # An irregular short train costs more to close than to issue directly.
            direct = direct or (
                pitches is None and len(stations) <= _DIRECT_SMALL_STATIONS
            )
            if not direct and len(stations) >= _MIN_REPEAT_STATIONS:
                # Long irregular trains use the same finite receiving action
                # algebra, regardless of their pitch-word periodicity.
                with LedgerReservation(ledger, build_owner) as graph_work:
                    graph_work.reserve(entries=1)
                    builder = FrontGeometryBuilder(self.station, graph_work)
                    root = builder.literal(stations, end)
                    try:
                        graph = compile_front_graph(
                            builder, root, self.cell, word, begin, first, ledger
                        )
                    except UnclosedFront:
                        # A literal source can still use the exact direct legs.
                        pass
                    else:
                        result = PaddedFront(begin, graph, ())
                        graph_work.transfer_to(
                            owner, entries=1, nodes=result.retained_nodes
                        )
                        return result
            reservation.reserve(nodes=47 * len(stations))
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
            reservation.transfer_to(owner, entries=1, nodes=result.retained_nodes)
            return result

    def issue_repeated_slp(
        self, arena: SLPNodeArena, root: int, ledger: ResourceLedger, owner: int
    ) -> PaddedFront | None:
        """Admit a fixed train or an irregular packet-aligned source grammar."""
        if getattr(arena, "node_storage_poisoned", False):
            return None
        fixed = self._issue_fixed_slp(arena, root, ledger, owner)
        if fixed is not None:
            return fixed
        if type(root) is not int or not 0 <= root < len(arena.nodes):
            return None
        node = arena.nodes[root]
        if node.kind != "CONCAT":
            return None
        header = arena.nodes[node.left]
        if header.length == _WIDTH:
            head, gap = node.left, None
        elif header.kind == "CONCAT" and arena.nodes[header.left].length == _WIDTH:
            head, gap = header.left, header.right
        else:
            return None
        word = bytes(symbol_at(arena, head, i) for i in range(_WIDTH))
        if word not in _STAIRCASE + _STAIRCASE:
            return None
        build_owner = ledger.register("padded-front-graph-build", "temporary_work")
        with LedgerReservation(ledger, build_owner) as work:
            work.reserve(entries=1, nodes=_WIDTH)
            first = _WIDTH
            if gap is not None:
                values = fold_slp_dag(
                    arena,
                    gap,
                    empty_value=True,
                    terminal_value=lambda digit: digit == CLEAR[0],
                    concatenate=lambda left, right: left and right,
                    repeat=lambda value, count: count == 0 or value,
                    on_schedule=lambda _: work.reserve(nodes=1),
                    on_unschedule=lambda count: work.release(nodes=count),
                    on_evaluate=lambda _: work.reserve(nodes=1),
                )
                if not values[gap]:
                    return None
                first += arena.nodes[gap].length
            builder = FrontGeometryBuilder(self.station, work)
            train = builder.grammar(arena, node.right)
            if train is None or builder.nodes[train].stations < 2:
                return None
            require_padded_word(
                padded_sheet(self.station + _QUIET_PORT, self.cell, ledger),
                self.station,
            )
            try:
                graph = compile_front_graph(
                    builder, train, self.cell, word, 0, first, ledger
                )
            except UnclosedFront:
                return None
            result = PaddedFront(0, graph, ())
            work.transfer_to(owner, entries=1, nodes=result.retained_nodes)
            return result

    def _issue_fixed_slp(
        self, arena: SLPNodeArena, root: int, ledger: ResourceLedger, owner: int
    ) -> PaddedFront | None:
        """Authenticate a repeated packet root and reuse the same front action.

        The source itself must establish the staircase, first gap, packet,
        repeat and clear joins. Never decode a width-sized source integer.
        The station count belongs to the geometry, not the action key.
        """
        if type(root) is not int or not 0 <= root < len(arena.nodes):
            return None
        node = arena.nodes[root]
        if node.kind != "CONCAT":
            return None
        header, train = arena.nodes[node.left], arena.nodes[node.right]
        if header.kind != "CONCAT" or train.kind != "REPEAT" or train.count < 2:
            return None
        block = arena.nodes[train.child]
        if block.kind != "CONCAT":
            return None
        head, first_gap = arena.nodes[header.left], arena.nodes[header.right]
        packet, gap = arena.nodes[block.left], arena.nodes[block.right]
        if (
            head.length != _WIDTH
            or packet.length != len(self.station)
            or gap.length < 4
        ):
            return None
        build_owner = ledger.register("padded-front-slp-build", "temporary_work")
        with LedgerReservation(ledger, build_owner) as reservation:
            reservation.reserve(nodes=2 * _WIDTH)
            word = bytes(symbol_at(arena, header.left, i) for i in range(_WIDTH))
            if word not in _STAIRCASE + _STAIRCASE:
                return None
            if (
                bytes(symbol_at(arena, block.left, i) for i in range(packet.length))
                != self.station
            ):
                return None
            for clear_root in (header.right, block.right):
                with LedgerReservation(ledger, build_owner) as scratch:
                    values = fold_slp_dag(
                        arena,
                        clear_root,
                        empty_value=True,
                        terminal_value=lambda digit: digit == CLEAR[0],
                        concatenate=lambda left, right: left and right,
                        repeat=lambda value, count: count == 0 or value,
                        on_schedule=lambda _: scratch.reserve(nodes=1),
                        on_unschedule=lambda count: scratch.release(nodes=count),
                        on_evaluate=lambda _: scratch.reserve(nodes=1),
                    )
                    if not values[clear_root]:
                        return None
            reservation.release(nodes=2 * _WIDTH)
            require_padded_word(
                padded_sheet(self.station + _QUIET_PORT, self.cell, ledger),
                self.station,
            )
            pitch = packet.length + gap.length
            positions = _PitchStations(
                _WIDTH + first_gap.length, (0,), pitch, train.count
            )
            reservation.reserve(entries=1, nodes=36 + 48 * _FIXED_CLOSURE_STATES)
            action = self._repeat(0, word, positions, (pitch,), ledger)
            if action is None:
                return None
            result = PaddedFront(0, positions, (), action)
            reservation.transfer_to(owner, entries=1, nodes=result.retained_nodes)
            ledger.bump(keys.REFLECTED_STRIP_FRONT_FIXED_TRAIN_ISSUES)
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
        if isinstance(source.stations, FrontGraph):
            frame = source.stations.frame(self.cell, self.station, pairs, ledger)
        else:
            repeated = source.repeated
            effective_pairs = pairs
            if repeated is None:
                for leg in source.legs:
                    if leg.end is None or pairs < leg.end:
                        break
                else:
                    raise ArithmeticError("padded front has no final action")
            else:
                if repeated.fixed_pitch is None:
                    index = source.station_at_or_before(front + _WIDTH + 1)
                else:
                    offset = source.stations[0] - source.begin - _WIDTH
                    index = (2 * pairs + 1 - offset) // repeated.fixed_pitch
                if index < 0:
                    leg = repeated.prefix
                elif pairs >= repeated.tail.begin:
                    leg = repeated.tail
                else:
                    selected = (
                        index
                        if index < len(repeated.crossings)
                        else (
                            repeated.entry + (index - repeated.entry) % repeated.period
                        )
                    )
                    local = source.stations[index] - source.begin - _WIDTH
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

        stop = raw_start + count
        frame_end = front + _WIDTH
        if stop <= frame_end:
            return tuple(frame[raw_start - front : stop - front])

        stations = source.stations
        if count < 32 and isinstance(stations, tuple):

            def digit(column: int) -> int:
                if column < frame_end:
                    return frame[column - front]
                station = stations[max(0, bisect_right(stations, column) - 1)]
                return piece(self.station, column - station)

            return tuple(digit(column) for column in range(raw_start, stop))

        cursor = raw_start
        output = bytearray()
        if cursor < frame_end:
            end = min(stop, frame_end)
            output.extend(frame[cursor - front : end - front])
            cursor = end

        # Outside the leading characteristic each source station is fixed.
        # Traverse the authenticated ordered positions once and copy each
        # intersecting fragment, filling intervening columns with background.
        index = source.station_at_or_before(cursor)
        index = max(0, index)
        while cursor < stop and index < source.station_count:
            station = stations[index]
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
