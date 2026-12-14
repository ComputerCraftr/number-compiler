"""Finite receiving actions for ordered, non-periodic staircase trains.

The geometry DAG contains station positions and repeat extents. Its action
bank contains only complete transformations of the authenticated finite
(frame, half-port) alphabet. Equal transformations share an action ID even
when their source geometries differ. Repeats are powered in that bank.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import NamedTuple

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_contacts import CLEAR
from .slp_interval import SLPNodeArena, fold_slp_dag

_Cell = Callable[[int, int, int], int]
_State = tuple[bytes, bool]
_Action = tuple[int, ...]
_WIDTH = 10
_QUIET_LIMIT = 16
# A packet can leave one half-port pending. This threshold supplies at least
# 17 complete clear pairs, even after finishing that half-port.
_GAP_LIMIT = 36


class UnclosedFront(ValueError):
    """The finite quiet-return guard could not be authenticated."""


def _step(cell: _Cell, frame: bytes, port: bytes, ledger: ResourceLedger) -> bytes:
    inputs = frame + port
    ledger.bump(keys.REFLECTED_STRIP_FRONT_LOCAL_CELLS, _WIDTH)
    return bytes(
        cell(a, b, c) for a, b, c in zip(inputs, inputs[1:], inputs[2:], strict=False)
    )


def _quiet(cell: _Cell, state: _State, length: int, ledger: ResourceLedger) -> _State:
    frame, pending = state
    pairs, half = divmod(length + int(pending), 2)
    for index in range(min(pairs, _QUIET_LIMIT + 1)):
        following = _step(cell, frame, CLEAR * 2, ledger)
        if following == frame:
            ledger.bump(keys.REFLECTED_STRIP_FRONT_FIXED_RETURNS)
            return frame, bool(half)
        frame = following
        if index == _QUIET_LIMIT:
            # Do not replace a long clear port by a bounded one until a
            # genuine fixed state has been reached.
            raise UnclosedFront("clear port does not have a guarded fixed return")
    return frame, bool(half)


def _packet(
    cell: _Cell, station: bytes, state: _State, length: int, ledger: ResourceLedger
) -> _State:
    frame, pending = state
    word = CLEAR * int(pending) + station[:length]
    for index in range(0, len(word) - 1, 2):
        frame = _step(cell, frame, word[index : index + 2], ledger)
    half = bool(len(word) % 2)
    remaining = max(0, length - len(station))
    if half and remaining:
        frame = _step(cell, frame, word[-1:] + CLEAR, ledger)
        remaining -= 1
        half = False
    if half and word[-1:] != CLEAR:
        # Complete packets end in clear space. A partial packet query ends
        # on an even global port boundary, so it cannot leave a station digit.
        raise UnclosedFront("packet has an unresolved non-clear half-port")
    return _quiet(cell, (frame, half), remaining, ledger)


def _packet_outlets(
    cell: _Cell,
    station: bytes,
    state: _State,
    gaps: tuple[int, ...],
    ledger: ResourceLedger,
) -> tuple[_State, ...]:
    """Contract the common station core once for all guarded clear ports."""
    frame, pending = state
    word = CLEAR * int(pending) + station
    for index in range(0, len(word) - 1, 2):
        frame = _step(cell, frame, word[index : index + 2], ledger)
    consumed = len(word) % 2
    if consumed:
        frame = _step(cell, frame, word[-1:] + CLEAR, ledger)
    demands = tuple(divmod(gap - consumed, 2) for gap in gaps)
    frames = [frame]
    maximum = max(pairs for pairs, _ in demands)
    for index in range(min(maximum, _QUIET_LIMIT + 1)):
        following = _step(cell, frame, CLEAR * 2, ledger)
        if following == frame:
            ledger.bump(keys.REFLECTED_STRIP_FRONT_FIXED_RETURNS)
            return tuple(
                (frames[min(pairs, index)], bool(half)) for pairs, half in demands
            )
        if index == _QUIET_LIMIT:
            raise UnclosedFront("clear port does not have a guarded fixed return")
        frame = following
        frames.append(frame)
    return tuple((frames[pairs], bool(half)) for pairs, half in demands)


def _normal_gap(gap: int) -> int:
    return min(gap, _GAP_LIMIT + gap % 2)


def _compose(left: _Action, right: _Action) -> _Action:
    return tuple(right[index] for index in left)


def _power(action: _Action, exponent: int) -> _Action:
    result = tuple(range(len(action)))
    while exponent:
        if exponent & 1:
            result = _compose(result, action)
        exponent >>= 1
        if not exponent:
            break
        squared = _compose(action, action)
        if squared == action:
            return _compose(result, action)
        action = squared
    return result


class _Geometry(NamedTuple):
    kind: str
    left: int
    right: int
    width: int
    stations: int


class _Grammar(NamedTuple):
    width: int
    clear: bool
    literal: bytes | None
    train: int | None


class FrontGeometryBuilder:
    """Intern spatial grammar nodes before constructing any receiving action."""

    def __init__(self, station: bytes, work: LedgerReservation) -> None:
        self.station = station
        self.work = work
        self.nodes: list[_Geometry] = []
        self.ids: dict[tuple[str, int, int], int] = {}

    def _intern(self, node: _Geometry) -> int:
        key = node.kind, node.left, node.right
        found = self.ids.get(key)
        if found is not None:
            return found
        self.work.reserve(nodes=12)
        index = len(self.nodes)
        self.nodes.append(node)
        self.ids[key] = index
        return index

    def packet(self, gap: int) -> int:
        if gap < 4:
            raise ValueError("station gap is not clear")
        return self._intern(_Geometry("packet", gap, 0, len(self.station) + gap, 1))

    def repeat(self, child: int, copies: int) -> int:
        if copies == 1:
            return child
        node = self.nodes[child]
        if node.kind == "repeat":
            copies *= node.right
            child = node.left
            node = self.nodes[child]
        return self._intern(
            _Geometry(
                "repeat", child, copies, node.width * copies, node.stations * copies
            )
        )

    def join(self, left: int, right: int) -> int:
        if left == right:
            return self.repeat(left, 2)
        a, b = self.nodes[left], self.nodes[right]
        return self._intern(
            _Geometry("join", left, right, a.width + b.width, a.stations + b.stations)
        )

    def literal(self, stations: Sequence[int], end: int) -> int:
        # Source positions are spatial input geometry, not a receiving trace.
        self.work.reserve(nodes=2 * len(stations))
        row = [
            self.packet(b - a - len(self.station))
            for a, b in zip(stations, stations[1:], strict=False)
        ]
        row.append(self.packet(max(4, end - stations[-1] - len(self.station))))
        while len(row) > 1:
            row = [
                self.join(row[i], row[i + 1]) if i + 1 < len(row) else row[i]
                for i in range(0, len(row), 2)
            ]
        return row[0]

    def grammar(self, arena: SLPNodeArena, root: int) -> int | None:
        """Authenticate packet-aligned CONCAT/REPEAT joins without expansion."""
        width = len(self.station)

        def terminal(digit: int) -> _Grammar:
            return _Grammar(
                1, digit == CLEAR[0], bytes((digit,)) if 0 <= digit <= 9 else None, None
            )

        def join(a: _Grammar, b: _Grammar) -> _Grammar:
            size = a.width + b.width
            literal = (
                a.literal + b.literal
                if size <= width and a.literal is not None and b.literal is not None
                else None
            )
            train = None
            if a.literal == self.station and b.clear and b.width >= 4:
                train = self.packet(b.width)
            elif a.train is not None and b.train is not None:
                train = self.join(a.train, b.train)
            return _Grammar(size, a.clear and b.clear, literal, train)

        def repeat(a: _Grammar, copies: int) -> _Grammar:
            size = a.width * copies
            literal = (
                a.literal * copies if size <= width and a.literal is not None else None
            )
            train = (
                self.repeat(a.train, copies)
                if a.train is not None and copies > 0
                else None
            )
            return _Grammar(size, a.clear or copies == 0, literal, train)

        values = fold_slp_dag(
            arena,
            root,
            empty_value=_Grammar(0, True, b"", None),
            terminal_value=terminal,
            concatenate=join,
            repeat=repeat,
            on_schedule=lambda _: self.work.reserve(nodes=1),
            on_unschedule=lambda count: self.work.release(nodes=count),
            on_evaluate=lambda _: self.work.reserve(nodes=width + 4),
            reclaim_values=True,
            on_reference_entry=lambda _: self.work.reserve(nodes=1),
            on_reference_release=lambda _: self.work.release(nodes=1),
            on_value_release=lambda _: self.work.release(nodes=width + 4),
        )
        return values[root].train


@dataclass(frozen=True, slots=True)
class FrontGraph:
    """Immutable source geometry and interned complete guarded transformations."""

    first: int
    begin: int
    word: bytes
    root: int
    geometry: tuple[_Geometry, ...]
    action_ids: tuple[int, ...]
    states: tuple[_State, ...]
    actions: tuple[_Action, ...]

    @property
    def count(self) -> int:
        return self.geometry[self.root].stations

    @property
    def retained_nodes(self) -> int:
        return (
            32
            + 6 * len(self.geometry)
            + 12 * len(self.states)
            + sum(2 + len(action) for action in self.actions)
        )

    def binding(self) -> tuple[object, ...]:
        return (
            self.first,
            self.begin,
            self.word,
            self.root,
            self.geometry,
            self.action_ids,
            self.states,
            self.actions,
        )

    def __getitem__(self, index: int) -> int:
        if index < 0:
            index += self.count
        if not 0 <= index < self.count:
            raise IndexError(index)
        node_id, position = self.root, self.first
        while True:
            node = self.geometry[node_id]
            if node.kind == "packet":
                return position
            child = self.geometry[node.left]
            if node.kind == "repeat":
                copies, index = divmod(index, child.stations)
                position += copies * child.width
                node_id = node.left
            elif index < child.stations:
                node_id = node.left
            else:
                index -= child.stations
                position += child.width
                node_id = node.right

    def at_or_before(self, column: int) -> int:
        if column < self.first:
            return -1
        offset = column - self.first
        if offset >= self.geometry[self.root].width:
            return self.count - 1
        node_id, index = self.root, 0
        while True:
            node = self.geometry[node_id]
            if node.kind == "packet":
                return index
            child = self.geometry[node.left]
            if node.kind == "repeat":
                copies, offset = divmod(offset, child.width)
                index += copies * child.stations
                node_id = node.left
            elif offset < child.width:
                node_id = node.left
            else:
                offset -= child.width
                index += child.stations
                node_id = node.right

    def action(self, node: int) -> _Action:
        return self.actions[self.action_ids[node]]

    def frame(
        self, cell: _Cell, station: bytes, pairs: int, ledger: ResourceLedger
    ) -> bytes:
        prefix = self.first - self.begin - _WIDTH
        length = 2 * pairs
        if length < prefix:
            return _quiet(cell, (self.word, False), length, ledger)[0]
        offset = length - prefix
        node_id, state = self.root, 0
        if offset >= self.geometry[node_id].width:
            state = self.action(node_id)[state]
            return _quiet(
                cell, self.states[state], offset - self.geometry[node_id].width, ledger
            )[0]
        # Descend only the unresolved prefix. Every complete sibling is a
        # canonical receiving action, never a list of its station occurrences.
        owner = ledger.register("padded-front-graph-read", "temporary_work")
        with ledger.reservation(owner, nodes=4 * len(self.states)):
            while True:
                node = self.geometry[node_id]
                if node.kind == "packet":
                    return _packet(cell, station, self.states[state], offset, ledger)[0]
                child = self.geometry[node.left]
                if node.kind == "repeat":
                    copies, offset = divmod(offset, child.width)
                    if copies:
                        state = _power(self.action(node.left), copies)[state]
                    node_id = node.left
                elif offset < child.width:
                    node_id = node.left
                else:
                    offset -= child.width
                    state = self.action(node.left)[state]
                    node_id = node.right


def compile_front_graph(
    builder: FrontGeometryBuilder,
    root: int,
    cell: _Cell,
    word: bytes,
    begin: int,
    first: int,
    ledger: ResourceLedger,
) -> FrontGraph:
    """Close the receiver alphabet, then compose the source DAG in that algebra."""
    work = builder.work
    gaps = tuple(
        sorted(
            {_normal_gap(node.left) for node in builder.nodes if node.kind == "packet"}
        )
    )
    initial = _quiet(cell, (word, False), first - begin - _WIDTH, ledger)
    states: list[_State] = []
    state_ids: dict[_State, int] = {}
    transitions: dict[int, list[int]] = {gap: [] for gap in gaps}

    def admit(state: _State) -> int:
        found = state_ids.get(state)
        if found is not None:
            return found
        work.reserve(nodes=16 + len(gaps))
        index = len(states)
        state_ids[state] = index
        states.append(state)
        return index

    admit(initial)
    # This worklist is a closure over distinct semantic states, not a walk
    # over the source's repeated positions. Every generator acts on every row.
    scratch = 12 * (_QUIET_LIMIT + 2) + 4 * len(gaps)
    work.reserve(nodes=scratch)
    for state in states:
        # The local core is common to every gap generator. Reuse its exact
        # ordered clear-prefix responses, not the station occurrence.
        outlets = _packet_outlets(cell, builder.station, state, gaps, ledger)
        for gap, outlet in zip(gaps, outlets, strict=True):
            transitions[gap].append(admit(outlet))
    work.release(nodes=scratch)
    actions: list[_Action] = []
    action_ids: dict[_Action, int] = {}
    geometry_actions: list[int] = []
    work.reserve(nodes=4 * len(states) + len(builder.nodes) + 32)

    def intern(action: _Action) -> int:
        found = action_ids.get(action)
        if found is not None:
            return found
        work.reserve(nodes=4 + len(action))
        index = len(actions)
        actions.append(action)
        action_ids[action] = index
        return index

    for node in builder.nodes:
        if node.kind == "packet":
            action = tuple(transitions[_normal_gap(node.left)])
        elif node.kind == "join":
            action = _compose(
                actions[geometry_actions[node.left]],
                actions[geometry_actions[node.right]],
            )
        else:
            action = _power(actions[geometry_actions[node.left]], node.right)
        geometry_actions.append(intern(action))
    graph = FrontGraph(
        first,
        begin,
        word,
        root,
        tuple(builder.nodes),
        tuple(geometry_actions),
        tuple(states),
        tuple(actions),
    )
    # Check the actual terminal seam independently of the normalized gaps.
    final = graph.action(root)[0]
    _quiet(cell, graph.states[final], 2 * (_QUIET_LIMIT + 1), ledger)
    return graph
