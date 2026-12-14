"""Exact finite all-inlet closure of two issued reflected source boundaries."""

from __future__ import annotations

from collections import deque
from collections.abc import Generator
from contextlib import closing, contextmanager
from dataclasses import dataclass, field
from itertools import islice
from typing import TYPE_CHECKING, Literal, Self, TypeVar

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import value_from_lsd_digits

from .dyadic_residue import two_tick_aperture
from .parent_relative_rails import (
    RelativeRailReadout,
    reflected_parent_ports,
    solve_relative_rails,
)
from .shared_band_compiler import (
    BAND as _BAND,
)
from .shared_band_compiler import (
    CONTEXT as _BAND_CONTEXT,
)
from .shared_band_compiler import (
    PARENT_WIDTH as _PARENT_WIDTH,
)
from .shared_band_compiler import (
    PERIOD as _PERIOD,
)
from .shared_band_compiler import (
    TRAIN as _TRAIN,
)
from .shared_band_compiler import (
    compile_shared_band,
)
from .temporal_hashlife_borders import PHYSICAL_GROWTH_CYCLES

if TYPE_CHECKING:
    from number_compiler.arithmetic.polynomials.primary_jet import PrimaryJetBlock

    from .power import DoubleReverseTerm
    from .temporal_hashlife_types import DoubleReverseSLPID


@dataclass(frozen=True, slots=True)
class IssuedBoundaryRoots:
    root: int
    handle: DoubleReverseSLPID
    width: int
    phase: int
    current_low: bytes
    following_low: bytes


def _require_completed_boundary(
    term: DoubleReverseTerm, root: int, handle: DoubleReverseSLPID
) -> None:
    if (
        term.issued_completed_endpoint_root() != root
        or term.temporal_engine.root_of(handle) != root
    ):
        raise ValueError("joined cut source was retired")


def issued_boundary_roots(term: DoubleReverseTerm, context: int) -> IssuedBoundaryRoots:
    """Read both parity roots from one already certified physical row."""
    context = require_integer(context, "reflected context", 2)
    root = term.issued_completed_endpoint_root()
    if root is None:
        raise ValueError("reflected roots require an already issued endpoint")
    engine = term.temporal_engine
    width = engine.arena.nodes[root].length
    phase = engine.certify(root)
    if context >= width:
        raise ValueError("reflected context needs one exterior source digit")
    if phase is None:
        raise ValueError("reflected roots require the exact C0 phase")
    handle = engine.scoped_handle(root)
    with closing(term.issued_symbols(root, reverse=True)) as digits:
        current = bytes(islice(digits, context))
    carry = 0
    following = bytearray()
    with closing(term.issued_symbols(root, reverse=False)) as digits:
        # Reflection brings the old high edge to the multiplication inlet.
        for digit in islice(digits, context):
            carry, emitted = divmod(2 * digit + carry, 10)
            following.append(emitted)
    if len(current) != context or len(following) != context:
        raise ArithmeticError("issued reflected context lost its alignment")
    _require_completed_boundary(term, root, handle)
    return IssuedBoundaryRoots(root, handle, width, phase, current, bytes(following))


@dataclass(frozen=True, slots=True)
class ReflectedBoundaryClosure:
    width: int
    period: int
    context: int
    states: frozenset[tuple[int, bytes]]
    suffixes: tuple[bytes, ...]
    physical_growth: tuple[int, ...]
    checked_edges: int

    def ends(self, phase: int) -> tuple[str, str]:
        phase %= self.period
        here = self.suffixes[phase]
        following = self.suffixes[(phase + 1) % self.period]
        next_value = value_from_lsd_digits(following, 10)
        if next_value % 2:
            raise ValueError("next source projection does not divide by two")
        prefix_value = next_value // 2 % 10**self.width
        prefix = f"{prefix_value:0{self.width}d}"[::-1]
        suffix = "".join(str(digit) for digit in reversed(here[: self.width]))
        return prefix, suffix


def close_reflected_boundary(
    first: bytes,
    second: bytes,
    *,
    width: int,
    period: int,
    max_states: int,
    max_edges: int,
) -> ReflectedBoundaryClosure:
    """Enumerate a source-rooted miter over every ten-digit exterior choice."""
    if (
        type(width) is not int
        or width < 1
        or type(period) is not int
        or period < 4
        or period % 4
        or type(max_states) is not int
        or max_states < 2
        or type(max_edges) is not int
        or max_edges < 1
        or type(first) is not bytes
        or type(second) is not bytes
        or len(first) != len(second)
        or len(first) < width + 1
        or any(digit > 9 for digit in first + second)
    ):
        raise ValueError("invalid reflected boundary closure request")
    if period > max_states:
        raise ValueError("reflected closure state budget exceeded")
    if 10 * period > max_edges:
        raise ValueError("reflected closure edge budget exceeded")
    context = len(first)
    output: list[bytes | None] = [None] * period
    growth: list[int | None] = [None] * period
    states: set[tuple[int, bytes]] = set()
    edges = 0

    def record(phase: int, digits: bytes, quiet: int) -> None:
        if not digits or digits[0] == 0 or int(digits[0] < 5) != quiet:
            raise ValueError("reflected source violates the phase guard")
        projected = digits[: width + 1]
        if len(projected) != width + 1:
            raise ValueError("reflected source does not cover the observation")
        if output[phase] is not None and output[phase] != projected:
            raise ValueError("reflected observation splits at a returning phase")
        if growth[phase] is not None and growth[phase] != 1 - quiet:
            raise ValueError("reflected phase has inconsistent width growth")
        output[phase] = projected
        growth[phase] = 1 - quiet

    queue = deque(enumerate((first, second)))
    states.update(queue)
    while queue:
        phase, source = queue.popleft()
        quiet = int(source[0] < 5)
        record(phase, source, quiet)
        for exterior in range(10):
            if edges >= max_edges:
                raise ValueError("reflected closure edge budget exceeded")
            successor = two_tick_aperture(source + bytes((exterior,)), quiet, context)
            successor_phase = (phase + 2) % period
            record(successor_phase, successor, 1 - quiet)
            edges += 1
            state = (successor_phase, successor)
            if state not in states:
                if len(states) >= max_states:
                    raise ValueError("reflected closure state budget exceeded")
                states.add(state)
                queue.append(state)
    if any(word is None for word in output) or any(bit is None for bit in growth):
        raise ValueError("reflected closure omits a phase")
    return ReflectedBoundaryClosure(
        width,
        period,
        context,
        frozenset(states),
        tuple(word for word in output if word is not None),
        tuple(bit for bit in growth if bit is not None),
        edges,
    )


@dataclass(frozen=True, slots=True)
class JoinedCutProjection:
    """One selected physical width and two ordered cut-415 carry ports."""

    anchor_generation: int
    generation: int
    width: int
    position: int
    low_pair: tuple[int, int]
    high_pair: tuple[int, int]
    low_incoming_carry: int
    high_incoming_carry: int
    growth: int
    checked_states: int
    checked_edges: int


def _joined_label(
    closure: ReflectedBoundaryClosure, phase: int, position: int
) -> tuple[tuple[int, int], tuple[int, int], int, int, int]:
    low = closure.suffixes[phase]
    following = closure.suffixes[(phase + 1) % closure.period]
    growth = closure.physical_growth[phase]
    j = position
    low_pair = (low[j - growth], low[j + 1 - growth])
    prior = closure.suffixes[phase - 1]
    left, right, carry = reflected_parent_ports(
        prior[j - 2],
        prior[j - 1],
        1 - closure.physical_growth[phase - 1],
        int(prior[j] >= 5),
        following[j - 1],
        following[j],
        following[j + 1] & 1,
    )
    return low_pair, (left, right), carry, int(low_pair[1] >= 5), growth


_ISSUE_KEY = object()


class _IssueSeal:
    __slots__ = ("used",)

    def __init__(self, key: object) -> None:
        if key is not _ISSUE_KEY:
            raise ValueError("joined cut seal must be issued")
        self.used = False


@dataclass(frozen=True, slots=True)
class _IssuedCutReceipt:
    """A sealed phase word bound to one published physical source root."""

    _term: DoubleReverseTerm
    _root: int
    _handle: DoubleReverseSLPID
    _width: int
    _growth: tuple[int, ...]
    _labels: bytes
    checked_states: int
    checked_edges: int
    _owner: int
    _retained: int
    _seal: _IssueSeal = field(repr=False, compare=False)
    _period: int
    _position: int
    projection_work: tuple[int, int, int] = (0, 0, 0)
    _closed: bool = field(default=False, init=False)
    _snapshot: tuple[object, ...] | None = field(default=None, init=False, repr=False)

    def __post_init__(self) -> None:
        if type(self._seal) is not _IssueSeal or self._seal.used:
            raise ValueError("joined cut action was not issued")
        self._seal.used = True
        object.__setattr__(self, "_snapshot", self._current_binding())

    def _current_binding(self) -> tuple[object, ...]:
        return (
            self._term,
            self._root,
            self._handle,
            self._width,
            self._growth,
            self._labels,
            self.checked_states,
            self.checked_edges,
            self._owner,
            self._retained,
            self._seal,
            self._period,
            self._position,
            self.projection_work,
        )

    def _validate(self) -> None:
        snapshot = self._snapshot
        if self._closed or snapshot is None:
            raise ValueError("joined cut action is closed")
        current = self._current_binding()
        if (
            current != snapshot
            or current[0] is not snapshot[0]
            or current[5] is not snapshot[5]
            or current[10] is not snapshot[10]
        ):
            raise ValueError("joined cut action binding changed")
        self._term.validate_source_binding()
        _require_completed_boundary(self._term, self._root, self._handle)

    def _target_width(self, target: int) -> tuple[int, int, int]:
        self._validate()
        term = self._term
        target = require_integer(target, "joined cut target", term.generation)
        if target.bit_length() > term.max_state_bits:
            raise ValueError("joined cut target exceeds its query bit budget")
        offset = target - term.generation
        cycles, remaining = divmod(offset, 4)
        width = self._width + 2 * cycles + sum(self._growth[:remaining])
        if term.source_adapter.width_bits(width) > term.max_state_bits:
            raise ValueError("joined cut exceeds its physical state-bit budget")
        return target, offset, width

    def close(self) -> None:
        if not self._closed:
            snapshot = self._snapshot
            if snapshot is None:
                raise ValueError("joined cut action has no issued binding")
            term, owner, retained = snapshot[0], snapshot[8], snapshot[9]
            from .power import DoubleReverseTerm

            assert isinstance(term, DoubleReverseTerm)
            assert type(owner) is int and type(retained) is int
            object.__setattr__(self, "_closed", True)
            object.__setattr__(self, "_labels", b"")
            object.__setattr__(self, "_snapshot", None)
            ledger = term.resource_ledger
            ledger.release(owner, entries=1, nodes=retained)
            ledger.mark_disposed(owner)

    def __enter__(self) -> Self:
        self._validate()
        return self

    def __exit__(self, *_args: object) -> None:
        self.close()


class JoinedCutAction(_IssuedCutReceipt):
    """A ledger-owned projection of one checked physical source boundary."""

    __slots__ = ()

    def read(self, target: int) -> JoinedCutProjection:
        target, offset, width = self._target_width(target)
        term = self._term
        start = (offset % self._period) * 7
        a, b, c, d, lc, hc, growth = self._labels[start : start + 7]
        return JoinedCutProjection(
            term.generation,
            target,
            width,
            self._position,
            (a, b),
            (c, d),
            lc,
            hc,
            growth,
            self.checked_states,
            self.checked_edges,
        )


class ParentCutGuard(_IssuedCutReceipt):
    """An issued four-digit parent word at each protected physical phase."""

    __slots__ = ()

    def prepare_child_cut_1140(
        self,
        *,
        max_states: int = 40000,
        max_edges: int = 400000,
        context: int = 11,
    ) -> JoinedCutAction:
        """Check every adjoining inlet and issue the selected child ports.

        The parent's four source digits and the checked C0 width clock are inputs;
        the relative graph carries only the eleven adjoining source digits.
        """
        self._validate()
        term = self._term
        max_states = require_integer(max_states, "relative states", 2, 40000)
        max_edges = require_integer(max_edges, "relative edges", 1, 400000)
        context = require_integer(context, "relative context", 2, _EXTRA_CONTEXT)
        if max_states < _PERIOD or max_edges < 10 * _PERIOD:
            raise ValueError("relative closure budget is too small")
        nodes = max_states * (2 * context + 512) + _PERIOD * 2048
        entries = 3 * max_states + 32 * _PERIOD
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=entries, nodes=nodes
        ):
            rail, states, edges = _check_relative_child(
                self._labels, self._growth, context, max_states, max_edges
            )
            self._validate()
            return _publish_cut(
                JoinedCutAction,
                term,
                self._root,
                self._handle,
                self._width,
                self._growth,
                rail.labels,
                _PERIOD,
                _CHILD_WIDTH - 1,
                states,
                edges,
                (rail.threshold_phases, rail.parity_phases, rail.digit_phases),
            )


def prepare_joined_cut_415(
    term: DoubleReverseTerm, *, max_states: int, max_edges: int
) -> JoinedCutAction:
    """Check and read a bounded joined return from one completed source owner.

    The exact source at 9956 must already be present in the supplied owner.
    The graph covers both parity roots and all ten possible exterior digits.
    Its phase-indexed rows are temporary and disappear before publication.
    """
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm

    if type(term) is not DoubleReverseTerm:
        raise TypeError("joined cut needs its exact 2rev10 source owner")
    term.validate_source_binding()
    max_states = require_integer(max_states, "joined cut state cap", 1, 20_000)
    max_edges = require_integer(max_edges, "joined cut edge cap", 1, 200_000)
    if term.seed != 1 or term.generation != 9956:
        raise ValueError("joined cut requires the admitted seed-1 anchor at 9956")
    if term.issued_completed_endpoint_root() is None:
        raise ValueError("joined cut requires an already completed source endpoint")
    period = 1728
    context = 434
    cut = 414
    scratch_nodes = max_states * (2 * context + 512) + period * (context + 128)
    scratch_entries = max_states * 3 + period * 4
    with term.resource_ledger.reservation(
        term.scratch_owner, entries=scratch_entries, nodes=scratch_nodes
    ):
        roots = issued_boundary_roots(term, context)
        expected_growth = PHYSICAL_GROWTH_CYCLES[roots.phase]
        closure = close_reflected_boundary(
            roots.current_low,
            roots.following_low,
            width=cut + 1,
            period=period,
            max_states=max_states,
            max_edges=max_edges,
        )
        if any(
            bit != expected_growth[i % 4]
            for i, bit in enumerate(closure.physical_growth)
        ):
            raise ValueError("joined cut closure lost its physical width clock")
        # Each admitted selector and both incoming carries must reproduce the
        # next physical low digit and the next reflected high digit in order.
        for i in range(period):
            low, high, low_carry, high_carry, _ = _joined_label(closure, i, cut)
            _, next_high, _, _, _ = _joined_label(closure, (i + 1) % period, cut)
            if (2 * high[1] + low_carry) % 10 != closure.suffixes[(i + 1) % period][
                cut
            ] or (2 * low[0] + high_carry) % 10 != next_high[1]:
                raise ValueError("joined cut lost an ordered physical port")
        states, edges = len(closure.states), closure.checked_edges
        _require_completed_boundary(term, roots.root, roots.handle)
        labels = bytes(
            item
            for phase in range(period)
            for low, high, lc, hc, growth in (_joined_label(closure, phase, cut),)
            for item in (*low, *high, lc, hc, growth)
        )
        result = _publish_cut(
            JoinedCutAction,
            term,
            roots.root,
            roots.handle,
            roots.width,
            expected_growth,
            labels,
            period,
            cut,
            states,
            edges,
        )
        del closure, roots
        return result


_CutReceiptT = TypeVar("_CutReceiptT", bound=_IssuedCutReceipt)


def _publish_cut(
    receipt: type[_CutReceiptT],
    term: DoubleReverseTerm,
    root: int,
    handle: DoubleReverseSLPID,
    width: int,
    growth: tuple[int, ...],
    labels: bytes,
    period: int,
    position: int,
    states: int,
    edges: int,
    projection_work: tuple[int, int, int] = (0, 0, 0),
) -> _CutReceiptT:
    """Publish one compact response on its already checked source."""
    _require_completed_boundary(term, root, handle)
    owner = term.resource_ledger.register(
        f"joined-cut-{term.resource_ledger.owner_count}", "joined_cut_projection"
    )
    retained = len(labels) + 128
    reserved = False
    try:
        term.resource_ledger.reserve(owner, entries=1, nodes=retained)
        reserved = True
        return receipt(
            term,
            root,
            handle,
            width,
            growth,
            labels,
            states,
            edges,
            owner,
            retained,
            _IssueSeal(_ISSUE_KEY),
            period,
            position,
            projection_work,
        )
    except BaseException:
        if reserved:
            term.resource_ledger.release(owner, entries=1, nodes=retained)
        term.resource_ledger.mark_disposed(owner)
        raise


_PARENT_CONTEXT = 1158
_CHILD_WIDTH = 1140
_EXTRA_CONTEXT = 11


@contextmanager
def _checked_parent_boundary(
    term: DoubleReverseTerm, context: int, max_states: int, max_edges: int
) -> Generator[
    tuple[IssuedBoundaryRoots, tuple[int, ...], ReflectedBoundaryClosure], None, None
]:
    from .power import DoubleReverseTerm

    if type(term) is not DoubleReverseTerm:
        raise TypeError("relative parent needs its exact source owner")
    if term.issued_completed_endpoint_root() is None:
        raise ValueError("relative parent requires an already issued endpoint")
    max_states = require_integer(max_states, "parent states", 2, 50000)
    max_edges = require_integer(max_edges, "parent edges", 1, 500000)
    # A full parent receipt needs every phase and ten exterior checks at each.
    if max_states < _PERIOD:
        raise ValueError("reflected closure state budget exceeded")
    if max_edges < 10 * _PERIOD:
        raise ValueError("reflected closure edge budget exceeded")
    nodes = max_states * (2 * context + 512) + _PERIOD * (_PARENT_WIDTH + 128)
    entries = 3 * max_states + 4 * _PERIOD
    with term.resource_ledger.reservation(
        term.scratch_owner, entries=entries, nodes=nodes
    ):
        roots = issued_boundary_roots(term, context)
        growth = PHYSICAL_GROWTH_CYCLES[roots.phase]
        closure = close_reflected_boundary(
            roots.current_low,
            roots.following_low,
            width=_PARENT_WIDTH,
            period=_PERIOD,
            max_states=max_states,
            max_edges=max_edges,
        )
        if any(bit != growth[i % 4] for i, bit in enumerate(closure.physical_growth)):
            raise ValueError("parent closure lost its physical width clock")
        yield roots, growth, closure


def prepare_parent_cut_1139(
    term: DoubleReverseTerm, *, max_states: int = 50000, max_edges: int = 500000
) -> ParentCutGuard:
    """Issue four-digit parent guards from a completed physical source."""
    with _checked_parent_boundary(term, _PARENT_CONTEXT, max_states, max_edges) as (
        roots,
        growth,
        closure,
    ):
        clock = b"".join(
            word[_PARENT_WIDTH - 4 : _PARENT_WIDTH] for word in closure.suffixes
        )
        # The same charged source walk supplies both initial inward collars.
        end = _PARENT_WIDTH + _EXTRA_CONTEXT
        collars = (
            roots.current_low[_PARENT_WIDTH:end]
            + roots.following_low[_PARENT_WIDTH:end]
        )
        states, edges = len(closure.states), closure.checked_edges
        del closure
        return _publish_cut(
            ParentCutGuard,
            term,
            roots.root,
            roots.handle,
            roots.width,
            growth,
            clock + collars,
            _PERIOD,
            _PARENT_WIDTH - 1,
            states,
            edges,
        )


def _check_relative_child(
    checked: bytes,
    growth: tuple[int, ...],
    context: int,
    max_states: int,
    max_edges: int,
) -> tuple[RelativeRailReadout, int, int]:
    clock = tuple(checked[4 * i : 4 * i + 4] for i in range(_PERIOD))
    border_start = 4 * _PERIOD
    initial = (
        checked[border_start : border_start + context],
        checked[
            border_start + _EXTRA_CONTEXT : border_start + _EXTRA_CONTEXT + context
        ],
    )
    domains = [0] * _PERIOD
    queue = deque(enumerate(initial))
    seen = set(queue)
    edges = 0

    def extend(phase: int, word: bytes, exterior: int) -> bytes | None:
        quiet = 1 - growth[phase % 4]
        result = two_tick_aperture(
            clock[phase][-2:] + word + bytes((exterior,)), quiet, 2 + context
        )
        if quiet and result[1] != clock[(phase + 2) % _PERIOD][-1]:
            return None
        return result[2:]

    while queue:
        phase, word = queue.popleft()
        domains[phase] |= 1 << word[1]
        for exterior in range(10):
            if edges >= max_edges:
                raise ValueError("relative closure edge budget exceeded")
            edges += 1
            successor = extend(phase, word, exterior)
            if successor is None:
                continue
            state = ((phase + 2) % _PERIOD, successor)
            if state not in seen:
                if len(seen) >= max_states:
                    raise ValueError("relative closure state budget exceeded")
                seen.add(state)
                queue.append(state)
    if any(mask == 0 for mask in domains):
        raise ValueError("relative closure omits a phase")
    # The first digit of each two-tick successor must not depend on the
    # unissued exterior digit; no chronological child waveform is used.
    entries4 = [word[0] for word in initial]
    for phase, word in enumerate(initial):
        firsts = {
            v[0]
            for exterior in range(10)
            if (v := extend(phase, word, exterior)) is not None
        }
        if len(firsts) != 1:
            raise ValueError("relative entry splits across exterior inlets")
        entries4.append(firsts.pop())
    rail = solve_relative_rails(
        clock, tuple(growth[i % 4] for i in range(_PERIOD)), entries4, domains
    )
    labels = rail.labels
    if len(labels) != 7 * _PERIOD:
        raise ValueError("relative rail omitted an ordered phase")
    for phase in range(_PERIOD):
        j = 7 * phase
        a, b, c, d, lc, hc, bit = labels[j : j + 7]
        nj = 7 * ((phase + 1) % _PERIOD)
        na, nb, _, nd, _, _, ng = labels[nj : nj + 7]
        if (
            max(a, b, c, d) > 9
            or lc != int(c >= 5)
            or hc != int(b >= 5)
            or bit != growth[phase % 4]
            or (2 * d + lc) % 10 != (nb if ng else na)
            or (2 * a + hc) % 10 != nd
        ):
            raise ValueError("relative rail lost a physical ordered port")
    return rail, len(seen), edges


@dataclass(frozen=True, slots=True)
class BandPhaseProjection:
    """Ordered ports at a certified phase, without physical-width authority."""

    phase: int
    position: int
    low_pair: tuple[int, int]
    high_pair: tuple[int, int]
    low_incoming_carry: int
    high_incoming_carry: int
    growth: int


class SharedBandAction(_IssuedCutReceipt):
    """Indexed ordered responses on a checked, source-issued band."""

    __slots__ = ()

    def read_phase(self, offset: int, position: int) -> BandPhaseProjection:
        self._validate()
        offset = require_integer(offset, "band phase offset", 0)
        if offset.bit_length() > self._term.max_state_bits:
            raise ValueError("band phase exceeds its query bit budget")
        return self._project_phase(offset, position)

    def _project_phase(self, offset: int, position: int) -> BandPhaseProjection:
        position = require_integer(
            position, "band position", _PARENT_WIDTH, _PARENT_WIDTH + _BAND - 1
        )
        phase = offset % self._period
        i = position - _PARENT_WIDTH
        start = (_TRAIN + 1) * phase
        following = (_TRAIN + 1) * ((phase + 1) % self._period)
        low = self._labels[start : start + _TRAIN + 1]
        high = self._labels[following : following + _TRAIN + 1]
        growth = self._growth[phase % 4]
        a, b = low[i + 1 - growth], low[i + 2 - growth]
        c = high[i] // 2 + 5 * (high[i + 1] % 2)
        d = high[i + 1] // 2 + 5 * (high[i + 2] % 2)
        return BandPhaseProjection(
            phase, position, (a, b), (c, d), int(c >= 5), int(b >= 5), growth
        )

    def read(self, target: int, position: int) -> JoinedCutProjection:
        target, offset, width = self._target_width(target)
        response = self._project_phase(offset, position)
        return JoinedCutProjection(
            self._term.generation,
            target,
            width,
            position,
            response.low_pair,
            response.high_pair,
            response.low_incoming_carry,
            response.high_incoming_carry,
            response.growth,
            self.checked_states,
            self.checked_edges,
        )


class HermiteBandAction(SharedBandAction):
    """Bounded ordered projections from a checked positive-support quotient."""

    __slots__ = ()

    @property
    def packed_transition_evaluations(self) -> int:
        """Count actual packed successor evaluations for the checked graph."""
        self._validate()
        return 2 * self.checked_states

    def _project_phase(self, offset: int, position: int) -> BandPhaseProjection:
        from .hermite_band_graph import FIRST_INDEX, LAST_INDEX, OUTPUT_WIDTH

        position = require_integer(
            position,
            "Hermite band position",
            _PARENT_WIDTH + FIRST_INDEX + 1,
            _PARENT_WIDTH + LAST_INDEX,
        )
        phase = offset % self._period
        next_phase = (phase + 1) % self._period
        base = 2 + 2 * self._period
        index = position - _PARENT_WIDTH - FIRST_INDEX

        def selected(p: int) -> bytes:
            start = 2 + 2 * p
            group = int.from_bytes(self._labels[start : start + 2], "little")
            cell = base + group * OUTPUT_WIDTH + 8 * index
            return self._labels[cell : cell + 8]

        low, high = selected(phase), selected(next_phase)
        if len(low) != 8 or len(high) != 8 or low[6] != high[7]:
            raise ValueError("Hermite physical phase binding changed")
        return BandPhaseProjection(
            phase,
            position,
            (low[0], low[1]),
            (high[3], high[4]),
            high[5],
            low[2],
            low[6],
        )

    def read_hermite(
        self,
        target: int,
        start: int,
        stop: int,
        *,
        side: Literal["low", "reflected"] = "low",
    ) -> PrimaryJetBlock:
        """Return the ordered degree-two mod-16 signed jet of admitted digits."""
        from number_compiler.arithmetic.polynomials.primary_jet import PrimaryJetBlock

        from .hermite_band_graph import FIRST_INDEX, LAST_INDEX

        _, offset, _ = self._target_width(target)
        start = require_integer(
            start,
            "Hermite band start",
            _PARENT_WIDTH + FIRST_INDEX + 1,
            _PARENT_WIDTH + LAST_INDEX,
        )
        stop = require_integer(
            stop, "Hermite band stop", start + 1, _PARENT_WIDTH + LAST_INDEX + 1
        )
        if side not in ("low", "reflected"):
            raise ValueError("Hermite band side must be low or reflected")
        span = stop - start
        with self._term.resource_ledger.reservation(
            self._term.scratch_owner, entries=4 * span, nodes=256 + 64 * span
        ):
            result = PrimaryJetBlock.identity(3, 16)
            for position in range(start, stop):
                selected = self._project_phase(offset, position)
                digit = (
                    selected.low_pair[selected.growth]
                    if side == "low"
                    else selected.high_pair[1]
                )
                result = result.then(PrimaryJetBlock.digit(digit, degree=3, modulus=16))
            return result


class SharedBandParent(_IssuedCutReceipt):
    """Source-issued parent guard and a checked single exterior selector."""

    __slots__ = ()

    def prepare_hermite_band(
        self,
        *,
        max_states: int = 40000,
        max_edges: int = 400000,
        max_rounds: int = 64,
    ) -> HermiteBandAction:
        """Issue a bounded output quotient using this exact physical source."""
        from .hermite_band_graph import CONTEXT, compile_hermite_graph
        from .shared_band_compiler import INITIAL_OFFSET

        self._validate()
        max_states = require_integer(max_states, "Hermite states", 2, 40000)
        max_edges = require_integer(max_edges, "Hermite edges", 1, 400000)
        max_rounds = require_integer(max_rounds, "Hermite refinement rounds", 1, 64)
        if max_states < _PERIOD:
            raise ValueError("Hermite closure state budget exceeded")
        if max_edges < 10 * _PERIOD:
            raise ValueError("Hermite closure edge budget exceeded")
        term = self._term
        nodes = max_states * (2 * CONTEXT + 2048) + _PERIOD * 2048
        entries = max_states * 10 + _PERIOD * 16
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=entries, nodes=nodes
        ):
            roots = issued_boundary_roots(term, _PARENT_WIDTH + CONTEXT)
            if (
                roots.root != self._root
                or roots.handle != self._handle
                or roots.width != self._width
                or PHYSICAL_GROWTH_CYCLES[roots.phase] != self._growth
            ):
                raise ValueError("Hermite source binding changed")
            first = roots.current_low[_PARENT_WIDTH:]
            second = roots.following_low[_PARENT_WIDTH:]
            if (
                first[:_BAND_CONTEXT]
                != self._labels[INITIAL_OFFSET : INITIAL_OFFSET + _BAND_CONTEXT]
                or second[:_BAND_CONTEXT]
                != self._labels[
                    INITIAL_OFFSET + _BAND_CONTEXT : INITIAL_OFFSET + 2 * _BAND_CONTEXT
                ]
            ):
                raise ValueError("Hermite source collar differs from its parent")
            graph = compile_hermite_graph(
                self._labels[: 4 * _PERIOD],
                self._growth,
                (first, second),
                max_states=max_states,
                max_edges=max_edges,
                max_rounds=max_rounds,
            )
            self._validate()
            return _publish_cut(
                HermiteBandAction,
                term,
                roots.root,
                roots.handle,
                roots.width,
                self._growth,
                graph.payload,
                _PERIOD,
                _PARENT_WIDTH + 13,
                graph.states,
                graph.edges,
                (graph.classes, 0, 0),
            )

    def prepare_band(self) -> SharedBandAction:
        self._validate()
        term = self._term
        # Bound the simultaneous rail arrays, row words and output before allocation.
        nodes = _PERIOD * 512
        entries = _PERIOD * 8
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=entries, nodes=nodes
        ):
            labels = compile_shared_band(self._labels, self._growth)
            self._validate()
            return _publish_cut(
                SharedBandAction,
                term,
                self._root,
                self._handle,
                self._width,
                self._growth,
                labels,
                _PERIOD,
                _PARENT_WIDTH,
                self.checked_states,
                self.checked_edges,
            )


def prepare_shared_band_parent(
    term: DoubleReverseTerm, *, max_states: int = 50000, max_edges: int = 500000
) -> SharedBandParent:
    """Check the complete parent boundary and select the shared outer bit."""
    context = _PARENT_WIDTH + _BAND_CONTEXT
    with _checked_parent_boundary(term, context, max_states, max_edges) as (
        roots,
        growth,
        closure,
    ):
        selectors = bytearray([2] * _PERIOD)
        for phase, word in closure.states:
            if growth[phase % 4] == 0:
                bit = int(word[_PARENT_WIDTH + _TRAIN] >= 5)
                if selectors[phase] != 2 and selectors[phase] != bit:
                    raise ValueError(
                        "shared exterior selector splits at a returning phase"
                    )
                selectors[phase] = bit
        if any(selectors[i] == 2 for i in range(_PERIOD) if growth[i % 4] == 0):
            raise ValueError("shared exterior selector omits a quiet phase")
        parent = b"".join(
            word[_PARENT_WIDTH - 4 : _PARENT_WIDTH] for word in closure.suffixes
        )
        initial = (
            roots.current_low[_PARENT_WIDTH:context]
            + roots.following_low[_PARENT_WIDTH:context]
        )
        labels = parent + bytes(selectors) + initial
        states, edges = len(closure.states), closure.checked_edges
        del closure
        return _publish_cut(
            SharedBandParent,
            term,
            roots.root,
            roots.handle,
            roots.width,
            growth,
            labels,
            _PERIOD,
            _PARENT_WIDTH,
            states,
            edges,
        )
