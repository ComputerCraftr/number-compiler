"""Guarded weighted circle contraction for the admitted source-cycle locator.

The graph vertices supply the fork section.  A source phase is a coordinate
binding, not a recipe identity.  Sector first hits are interned in the orbit
frame relative to the *upper* decimal boundary.  Reachability is the union of
CRT supports under the guarded seam equations; no crossing count is used to
construct an action.  The elapsed clock is a linear contraction of those
supports, with the wrap transported at the physical origin.

This is an executable refinement candidate for the existing v4 source theorem;
no new native theorem or admission is asserted by this module.  The existing
admitted source and the exact selected recipe remain mandatory.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from os import environ
from typing import TYPE_CHECKING, NamedTuple

from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.crt_guard_arena import (
    AXES,
    CRTClockScratch,
    CRTGuardArena,
    RadixNode,
)
from number_compiler.sequences.comma.crt_source_geometry import (
    Chart,
    PackedSectorArcs,
    SectorArc,
    SourceSectorGeometry,
)
from number_compiler.sequences.comma.source_clock_locator import (
    check_fork,
    clock_sector,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SectorKey,
    validated_descriptor_sectors,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    Sector,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
    PERIOD,
    ClockAction,
    RationalOrigin,
    clock_words,
    native_sector_clock,
    weighted_arc_callable,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.crt_clock_observation import (
        CRTClockObservation,
    )
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.source_cycle_candidate import (
        SourceCycleCandidate,
    )
    from number_compiler.sequences.comma.source_cycle_file_revision import FileRevision

Charge = Callable[[int], None]


def chart_order(chart: Chart) -> tuple[int, bool, int]:
    kind, f, x = chart
    return f, kind == "Near", -x if kind == "Near" else x


def _before_origin(chart: Chart) -> bool:
    return chart_order(chart) < chart_order(("Near", 1, 1))


def guard_contains(nodes: Sequence[RadixNode | None], guard: int, phase: int) -> bool:
    while guard > 1:
        branch = nodes[guard]
        if branch is None:
            raise ArithmeticError("invalid frozen CRT guard")
        axis, children = branch
        guard = children[phase % AXES[axis]]
    return guard == 1


@dataclass(frozen=True, slots=True)
class GuardedCycle:
    nodes: tuple[RadixNode | None, ...]
    # Exact weights remain bound to source charts, not part of the seam ID.
    arcs: tuple[tuple[SectorArc, int], ...] | PackedSectorArcs
    starts: tuple[tuple[Chart, int], ...]
    graph: tuple[tuple[int, Chart], ...]
    denominator: int
    terms: tuple[tuple[tuple[int, tuple[int, int, int, int, int, int]], ...], ...]
    arc_cover: tuple[tuple[int, ...], ...]
    wrap: tuple[int, int, int, int, int, int]

    def iter_arcs(self) -> Iterator[tuple[SectorArc, int]]:
        return (
            self.arcs.iter_rows()
            if isinstance(self.arcs, PackedSectorArcs)
            else iter(self.arcs)
        )


def solve_guarded_cycle(
    cycle: SourceCycleCandidate,
    work: Charge,
    scratch: CRTClockScratch,
    report: Callable[[str, int], None],
    retain: Charge,
) -> GuardedCycle:
    m = CRTGuardArena(work, scratch.hold, scratch.drop)
    geometry = SourceSectorGeometry(work, scratch.hold)
    known: dict[Chart, int] = {}
    pending: dict[Chart, int] = {}
    queues: list[list[Chart]] = [[] for _ in range(10)]
    starts: dict[Chart, int] = {}
    stops: dict[int, int] = {}
    arcs: dict[SectorArc, int] = {}
    graph: list[tuple[int, Chart]] = []
    visits = partitions = 0
    scratch.hold(32)

    def add(chart: Chart, guard: int) -> None:
        old = known.get(chart, 0)
        new = m.union(old, guard, overlap_error="CRT closure revisits a physical chart")
        if chart not in known:
            scratch.hold(2)
        known[chart] = new
        staged = pending.get(chart)
        if staged is None:
            queues[chart[1]].append(chart)
            scratch.hold(2)
            pending[chart] = guard
        else:
            pending[chart] = new if staged == old else m.union(staged, guard)

    def root(chart: Chart, guard: int) -> None:
        if chart not in starts:
            scratch.hold(2)
        starts[chart] = m.union(starts.get(chart, 0), guard)

    # Only the canonical fork section is seeded. No use of row.crossings
    # as a loop bound, rank, or input to a first-hit proof.
    for row in cycle.rows:
        work(1)
        phase = (row.phase - ORIGIN_EXPONENT) % PERIOD
        chart: Chart = (
            ("Near", row.digit - 1, 1) if row.kind == "N" else ("Entry", row.digit, 0)
        )
        if graph and (phase, chart_order(chart)) <= (
            graph[-1][0],
            chart_order(graph[-1][1]),
        ):
            raise PermissionError("CRT fork section is not chronologically ordered")
        scratch.hold(2)
        graph.append((phase, chart))
        guard = m.scope(PERIOD, phase)
        root(chart, guard)
        add(chart, guard)
    if len(graph) != 314 or graph[0] != (0, ("Near", 1, 1)):
        raise PermissionError("CRT closure requires the admitted fork section")

    # Least closure of disjoint supports. Strict sector order batches all
    # currently known inputs to a chart; a decade crossing translates the
    # CRT support into the receiving coordinate system. There is no horizon.
    while pending:
        for f in range(1, 10):
            for chart in queues[f]:
                work(1)
                guard = pending.pop(chart)
                scratch.drop(2)
                visits += 1
                for slot, selected in enumerate(
                    m.partition(guard, geometry.period(chart))
                ):
                    partitions += 1
                    if not selected:
                        continue
                    arc = geometry.arc(chart, slot)
                    if arc not in arcs:
                        scratch.hold(1)
                    arcs[arc] = m.union(arcs.get(arc, 0), selected)
                    if arc.target is None:
                        if not arc.fork:
                            raise PermissionError(
                                "admitted CRT live section reaches a landmine"
                            )
                        stops[arc.fork] = m.union(
                            stops.get(arc.fork, 0),
                            selected,
                            overlap_error="CRT closure repeats a fork",
                        )
                    else:
                        if arc.advance:
                            selected = m.shift(selected)
                            root(arc.target, selected)
                        elif arc.target[1] <= chart[1]:
                            raise ArithmeticError("CRT sector action does not advance")
                        add(arc.target, selected)
            queues[f].clear()
    expected: dict[int, int] = {}
    for row in cycle.rows:
        expected[row.digit] = m.union(
            expected.get(row.digit, 0), m.scope(PERIOD, row.phase - ORIGIN_EXPONENT)
        )
    if expected != stops:
        raise PermissionError(
            "CRT first-hit support differs from admitted fork section"
        )

    # Aggregate affine cocycles by the *guard*, not by a raw phase. The
    # common denominator is independent of the number of cycle returns.
    den = lcm(
        *(
            w.denominator
            for arc in arcs
            for w in (arc.scale, arc.constant, arc.cycles_scale, arc.cycles_constant)
        )
    )
    terms: dict[int, tuple[int, int, int, int, int, int]] = {}
    wrap_a = wrap_b = 0
    group_wrap: tuple[int, int, int, int] = (0, 0, 0, 0)
    for arc, guard in arcs.items():
        work(1)
        a, b = int(arc.scale * den), int(arc.constant * den)
        group = (
            int(arc.cycles_scale * den),
            int(arc.cycles_constant * den),
            arc.prefix * den,
            den,
        )
        old = terms.get(guard, (0, 0, 0, 0, 0, 0))
        if guard not in terms:
            scratch.hold(6)
        terms[guard] = (
            old[0] + a,
            old[1] + b,
            old[2] + group[0],
            old[3] + group[1],
            old[4] + group[2],
            old[5] + group[3],
        )
        if _before_origin(arc.chart) and guard_contains(m.nodes, guard, 0):
            wrap_a += a
            wrap_b += b
            group_wrap = (
                group_wrap[0] + group[0],
                group_wrap[1] + group[1],
                group_wrap[2] + group[2],
                group_wrap[3] + group[3],
            )

    # Compact just the live reduced guard DAG. Drop all construction memos.
    live: set[int] = set()
    todo = list(arcs.values()) + list(starts.values())
    scratch.hold(2 * len(todo))
    while todo:
        u = todo.pop()
        if u > 1 and u not in live:
            work(1)
            live.add(u)
            todo.extend(m.get(u)[1])
    # The completed graph no longer consults construction-only algebra memos.
    # Drop their objects before returning their exact scratch reservation.
    binary_nodes = len(m.binary)
    partition_nodes = len(m.parts)
    shift_nodes = len(m.shifts)
    scope_nodes = len(m.scopes)
    intern_nodes = len(m.keys)
    m.binary.clear()
    m.parts.clear()
    m.shifts.clear()
    m.scopes.clear()
    m.keys.clear()
    scratch.drop(
        2 * binary_nodes
        + 3 * partition_nodes
        + shift_nodes
        + 2 * scope_nodes
        + intern_nodes
    )
    scratch.trim()
    # The frozen graph's IDs are topological and independent of phase occurrences.
    remap = {0: 0, 1: 1}
    nodes: list[RadixNode | None] = [None, None]
    cost = 16 + 2 * len(live) + 7 * len(arcs) + 2 * len(starts) + 2 * len(graph)
    retain(cost)
    for u in sorted(live):
        axis, children = m.get(u)
        remap[u] = len(nodes)
        nodes.append((axis, tuple(remap[v] for v in children)))
    frozen_arcs = tuple((arc, remap[guard]) for arc, guard in arcs.items())
    projected_terms: list[
        tuple[tuple[int, tuple[int, int, int, int, int, int]], ...]
    ] = []
    arc_cover: list[tuple[int, ...]] = []
    for coordinate in range(AXES[0]):
        covered: list[int] = []
        for arc_number, (_arc, guard) in enumerate(frozen_arcs):
            work(1)
            branch = nodes[guard]
            if (
                branch[1][coordinate]
                if branch is not None and branch[0] == 0
                else guard
            ):
                covered.append(arc_number)
        retain(len(covered))
        arc_cover.append(tuple(covered))
        projected: dict[int, tuple[int, int, int, int, int, int]] = {}
        for guard, weights in terms.items():
            work(1)
            node = remap[guard]
            branch = nodes[node]
            projected_guard = (
                branch[1][coordinate] if branch is not None and branch[0] == 0 else node
            )
            if projected_guard == 0:
                continue
            previous = projected.get(projected_guard, (0, 0, 0, 0, 0, 0))
            projected[projected_guard] = (
                previous[0] + weights[0],
                previous[1] + weights[1],
                previous[2] + weights[2],
                previous[3] + weights[3],
                previous[4] + weights[4],
                previous[5] + weights[5],
            )
        retain(8 * len(projected))
        projected_terms.append(tuple(projected.items()))
    result = GuardedCycle(
        tuple(nodes),
        frozen_arcs,
        tuple((c, remap[g]) for c, g in starts.items()),
        tuple(graph),
        den,
        tuple(projected_terms),
        tuple(arc_cover),
        (wrap_a, wrap_b, group_wrap[0], group_wrap[1], group_wrap[2], group_wrap[3]),
    )
    report("comma_crt_seam_geometries", len(geometry.seams))
    report(keys.COMMA_CRT_PROJECTED_BINDINGS, len(geometry.bindings))
    report(keys.COMMA_CRT_GUARD_VISITS, visits)
    report("comma_crt_local_partition_slots", partitions)
    report("comma_crt_guard_operations", m.operations)
    report(keys.COMMA_CRT_GUARD_NODES, len(live))
    report("comma_crt_weight_terms", len(terms))
    report("comma_crt_fork_actions", len(graph))
    return result


@dataclass(slots=True)
class _MomentFrame:
    guard: int
    stride: int
    offset: int
    length: int
    key: tuple[int, int, int, int] | None = None
    children: tuple[int, ...] = ()
    radix: int = 0
    next_child: int = 0
    total: int = 0
    count: int = 0


class CRTContraction:
    """Exact weighted CRT pullback to the smaller remaining circle.

    The returned moments are arithmetic readouts, not packed support IDs or
    replay certificates. No phase word or list of singleton cylinders is built.
    The scratch memo is capped by retained operand size.
    """

    def __init__(self, data: GuardedCycle, work: Charge, bits: Charge) -> None:
        self.data, self.work, self.bits = data, work, bits
        self.memo: dict[tuple[int, int, int, int], tuple[int, int]] = {}
        self.periods: dict[int, int] = {0: 1, 1: 1}
        self.radices: dict[int, int] = {}
        self.powers: dict[int, int] = {0: 1}
        self.memo_words = 0
        self.calls = 0
        self._selected_arcs: dict[int, list[SectorArc]] = {}

    def arcs_at(self, phase: int) -> list[SectorArc]:
        """Reuse only the chart groups demanded by this numerical selection."""
        result = self._selected_arcs.get(phase)
        if result is None:
            result = phase_arcs(self.data, phase, self.work)
            if len(self._selected_arcs) < 5:
                self._selected_arcs[phase] = result
        return result

    def power(self, n: int) -> int:
        found = self.powers.get(n)
        if found is None:
            self.bits(4 * n + 1)
            found = 10**n
            self.powers[n] = found
        return found

    def radix(self, u: int) -> int:
        q = self.radices.get(u)
        if q is None:
            branch = self.data.nodes[u]
            if branch is None:
                raise ArithmeticError("CRT contraction has malformed guard")
            axis, children = branch
            # The axes are prime except 4. Check the only proper periods.
            q = AXES[axis]
            if q == 4 and children[:2] == children[2:]:
                q = 2
            self.radices[u] = q
        return q

    def period(self, u: int) -> int:
        pending = [u]
        while pending:
            guard = pending[-1]
            if guard in self.periods:
                pending.pop()
                continue
            branch = self.data.nodes[guard]
            if branch is None:
                raise ArithmeticError("CRT contraction has malformed guard")
            _, children = branch
            unresolved = next((v for v in children if v not in self.periods), None)
            if unresolved is None:
                self.periods[guard] = lcm(
                    self.radix(guard), *(self.periods[v] for v in set(children))
                )
                pending.pop()
            else:
                pending.append(unresolved)
        return self.periods[u]

    def moment(self, u: int, stride: int, offset: int, length: int) -> tuple[int, int]:
        if length == 1:
            self.work(1)
            selected = int(guard_contains(self.data.nodes, u, offset))
            return selected, selected
        if length == 2:
            # Two exposed boundary coordinates need just their guard bits;
            # no guard period or child-frame expansion can help.
            self.work(2)
            left = int(guard_contains(self.data.nodes, u, offset))
            right = int(guard_contains(self.data.nodes, u, offset + stride))
            return left + self.power(stride) * right, left + right
        frames = [_MomentFrame(u, stride, offset, length)]
        weight = count = 0
        while frames:
            frame = frames[-1]
            if frame.key is None:
                found = self._start_moment(frame)
                if found is None:
                    continue
                weight, count = found
            elif frame.next_child < min(frame.radix, frame.length):
                j = frame.next_child
                frame.next_child += 1
                offset = frame.offset + frame.stride * j
                child = frame.children[offset % frame.radix]
                if child:
                    # j = k + q*l, with the remaining guard evaluated at l.
                    frames.append(
                        _MomentFrame(
                            child,
                            frame.stride * frame.radix,
                            offset,
                            1 + (frame.length - 1 - j) // frame.radix,
                        )
                    )
                continue
            else:
                weight, count = frame.total, frame.count
                cost = 4 + clock_words(weight, count)
                if self.memo_words + cost <= 10_240:
                    self.memo[frame.key] = (weight, count)
                    self.memo_words += cost
            frames.pop()
            if frames:
                parent = frames[-1]
                parent.total += (
                    self.power(parent.stride * (parent.next_child - 1)) * weight
                )
                parent.count += count
        return weight, count

    def _start_moment(self, frame: _MomentFrame) -> tuple[int, int] | None:
        u, stride, length = frame.guard, frame.stride, frame.length
        if not u or length <= 0:
            return 0, 0
        if length == 1:
            self.work(1)
            singleton = int(guard_contains(self.data.nodes, u, frame.offset))
            return singleton, singleton
        if u == 1:
            self.work(1)
            return (self.power(stride * length) - 1) // (self.power(stride) - 1), length
        # A narrow boundary demand does not need the period of a full
        # continuation language. For it the exact offset is already cheap.
        offset = frame.offset if length <= len(AXES) else frame.offset % self.period(u)
        key = (u, stride, offset, length)
        known = self.memo.get(key)
        if known is not None:
            return known
        branch = self.data.nodes[u]
        if branch is None:
            raise ArithmeticError("CRT contraction has malformed guard")
        self.work(1)
        self.calls += 1
        frame.key = key
        frame.children = branch[1]
        frame.radix = self.radix(u)
        return None

    def _range_channels(self, start: int, stop: int, channels: int) -> list[int]:
        totals = [0] * channels
        if stop - start <= 2 and all(
            phase in self._selected_arcs for phase in range(start, stop)
        ):
            # Reuse exposed boundary coordinates that are already known.
            # Do not acquire arc rows just to answer a scalar contraction.
            den = self.data.denominator
            for phase in range(start, stop):
                arcs = self.arcs_at(phase)
                power = self.power(phase)
                self.work(len(arcs))
                for arc in arcs:
                    numerator, divisor = arc.scale_parts
                    totals[0] += numerator * (den // divisor) * power
                    numerator, divisor = arc.constant_parts
                    totals[1] += numerator * (den // divisor)
                    if channels > 2:
                        numerator, divisor = arc.cycles_scale_parts
                        totals[2] += numerator * (den // divisor) * power
                        numerator, divisor = arc.cycles_constant_parts
                        totals[3] += numerator * (den // divisor)
                        totals[4] += arc.prefix * den
                        totals[5] += den
            if start == 0 and stop > 0:
                # phase_arcs excludes the left side of the physical seam;
                # callers subtract it after the raw phase-tuple contraction.
                for channel in range(channels):
                    totals[channel] += self.data.wrap[channel]
            return totals
        # This is a split on the first CRT coordinate, not a phase traversal.
        radix = AXES[0]
        for residue, guard_terms in enumerate(self.data.terms):
            first = start + (residue - start) % radix
            if first >= stop:
                continue
            length = 1 + (stop - 1 - first) // radix
            digit_factor = self.power(first)
            self.work(len(guard_terms))
            for guard, weights in guard_terms:
                weight, count = self.moment(guard, radix, first, length)
                weight *= digit_factor
                totals[0] += weights[0] * weight
                totals[1] += weights[1] * count
                if channels > 2:
                    totals[2] += weights[2] * weight
                    totals[3] += weights[3] * count
                    totals[4] += weights[4] * count
                    totals[5] += weights[5] * count
        return totals

    def _sum_channels(self, phase: int, channels: int) -> list[int]:
        if not 0 <= phase <= PERIOD + 1:
            raise ValueError("CRT prefix outside its circle")
        if phase == 0:
            return [0] * channels
        totals = self._range_channels(0, min(phase, PERIOD), channels)
        wrap = self.data.wrap
        for channel in range(channels):
            totals[channel] -= wrap[channel]
        if phase > PERIOD:
            factor = self.power(PERIOD)
            for channel in range(channels):
                totals[channel] += wrap[channel] * (factor if channel in (0, 2) else 1)
        return totals

    def prefix(self, phase: int) -> tuple[Fraction, Fraction]:
        scale, constant = self._sum_channels(phase, 2)
        return Fraction(scale, self.data.denominator), Fraction(
            constant, self.data.denominator
        )

    def between(self, start: int, stop: int) -> tuple[Fraction, Fraction]:
        """Contract a signed phase interval without rebuilding full prefixes."""
        if not (0 <= start <= PERIOD and 0 <= stop <= PERIOD):
            raise ValueError("CRT interval outside its circle")
        if start == stop:
            return Fraction(0), Fraction(0)
        direction = 1
        if start > stop:
            start, stop = stop, start
            direction = -1
        scale, constant = self._range_channels(start, stop, 2)
        if start == 0:
            scale -= self.data.wrap[0]
            constant -= self.data.wrap[1]
        return Fraction(direction * scale, self.data.denominator), Fraction(
            direction * constant, self.data.denominator
        )

    def grouped_prefix(self, phase: int) -> tuple[Fraction, Fraction, GroupingAction]:
        a, b, cycle_a, cycle_b, prefix, seams = self._sum_channels(phase, 6)
        den = self.data.denominator
        prefix_value, prefix_rem = divmod(prefix, den)
        seam_value, seam_rem = divmod(seams, den)
        if prefix_rem or seam_rem or prefix_value < 0 or seam_value < 0:
            raise ArithmeticError("CRT grouping channels did not close")
        cycles_scale = Fraction(cycle_a, den)
        cycles_constant = Fraction(cycle_b, den)
        return (
            Fraction(a, den),
            Fraction(b, den),
            GroupingAction(
                (cycles_scale.numerator, cycles_scale.denominator),
                (cycles_constant.numerator, cycles_constant.denominator),
                prefix_value,
                seam_value,
                phase,
            ),
        )


class GroupingAction(NamedTuple):
    """Immutable source writer grouping, separate from elapsed physical ticks."""

    cycles_scale_parts: tuple[int, int]
    cycles_constant_parts: tuple[int, int]
    prefix: int
    seams: int
    advance: int

    @property
    def cycles_scale(self) -> Fraction:
        return Fraction(*self.cycles_scale_parts)

    @property
    def cycles_constant(self) -> Fraction:
        return Fraction(*self.cycles_constant_parts)


@dataclass(frozen=True, slots=True)
class CRTWeightedClock:
    owner: IndexedSourceCycle
    revision: FileRevision
    data: GuardedCycle
    scale_parts: tuple[int, int]
    constant_parts: tuple[int, int]
    denominator: int
    geometric_parts: tuple[int, int]
    lower_digits: int
    upper_digits: int
    cycle_group: GroupingAction
    origin_group: tuple[int, int, int]

    @property
    def scale(self) -> Fraction:
        return Fraction(*self.scale_parts)

    @property
    def constant(self) -> Fraction:
        return Fraction(*self.constant_parts)

    @property
    def geometric(self) -> Fraction:
        return Fraction(*self.geometric_parts)

    def require_binding(self, source: IndexedSourceCycle) -> None:
        """Reject a foreign, revoked or changed source before using this clock."""
        if source is not self.owner:
            raise PermissionError("CRT clock belongs to a different source owner")
        source.require_active()
        if source.require_weighted_clock() is not self:
            raise PermissionError("CRT clock was not published by its source")

    @property
    def cycle_action(self) -> ClockAction:
        """The ordered full cycle's exact elapsed-time action."""
        return ClockAction(self.scale, self.constant, PERIOD)

    def project_entry(
        self,
        source: IndexedSourceCycle,
        phase: int,
        chart: Chart,
        work: Charge,
        bits: Charge,
    ) -> tuple[ClockAction, EntrySector]:
        """Bind one exact Entry chart and its prefix to the same source."""
        self.require_binding(source)
        if type(phase) is not int or not 0 <= phase <= PERIOD or chart[0] != "Entry":
            raise ValueError("invalid CRT Entry projection")
        with source.clock_workspace(nodes=24_576):
            contraction = CRTContraction(self.data, work, bits)
            scale, constant = contraction.prefix(phase)
            factor = contraction.power(phase)
            for arc in phase_arcs(self.data, phase, work):
                if arc.chart == chart:
                    sector = read_admitted_arc(
                        self.data,
                        arc,
                        phase,
                        ORIGIN_EXPONENT + phase,
                        source,
                        work,
                        bits,
                    )
                    if not isinstance(sector, EntrySector):
                        raise PermissionError("CRT projected chart is not an Entry")
                    self.require_binding(source)
                    return ClockAction(scale, constant, phase), sector
                scale += arc.scale * factor
                constant += arc.constant
        raise PermissionError("CRT requested Entry is outside its source guard")

    def clock_at(
        self, source: IndexedSourceCycle, index: int, work: Charge, bits: Charge
    ) -> CRTClockObservation:
        """Issue exact writer fields from one source-bound selected sector."""
        from number_compiler.sequences.comma.crt_clock_observation import clock_at

        return clock_at(self, source, index, work, bits)

    def origin(
        self, h: int, scale: Fraction = Fraction(0), constant: Fraction = Fraction(0)
    ) -> RationalOrigin:
        if h == 0:
            # The geometric cycle terms cancel before the first wrap. Do not
            # multiply an early literal query by the full cycle denominator.
            d = self.data.denominator
            a, c = scale * d, (ORIGIN_INDEX + constant) * d
            if a.denominator != 1 or c.denominator != 1:
                raise ArithmeticError("CRT first-cycle denominator did not close")
            return RationalOrigin(a.numerator, ORIGIN_EXPONENT, c.numerator, d)
        geometric = self.geometric
        a = (geometric + scale) * self.denominator
        c = (
            ORIGIN_INDEX
            - geometric * 10**ORIGIN_EXPONENT
            + self.constant * h
            + constant
        ) * self.denominator
        if a.denominator != 1 or c.denominator != 1:
            raise ArithmeticError("CRT weighted source denominator did not close")
        return RationalOrigin(
            a.numerator, ORIGIN_EXPONENT + PERIOD * h, c.numerator, self.denominator
        )


def build_crt_weighted_clock(
    source: IndexedSourceCycle, work: Charge, bits: Charge, retain: Charge
) -> CRTWeightedClock:
    """Construct a guarded circle from the authenticated graph, not its recipes."""
    source.require_active()
    revision = source.export_revision()
    if revision is None:
        raise PermissionError("CRT clock requires a stable source revision")
    cycle = source.clock_cycle(work)
    with source.clock_scratch() as reservation:
        data = solve_guarded_cycle(
            cycle, work, CRTClockScratch(reservation), source.ledger.bump, retain
        )
    # Bound the contraction workspace, including scalar moment caches and
    # finite-circle powers. No workspace survives index selection.
    with source.clock_workspace(nodes=24_576):
        contraction = CRTContraction(data, work, bits)
        a, b, cycle_group = contraction.grouped_prefix(PERIOD + 1)
        source.ledger.bump(keys.COMMA_CRT_WEIGHT_CONTRACTIONS, contraction.calls)
    from number_compiler.sequences.comma.crt_origin_group import origin_group

    prelude_group = origin_group(source, work, bits)
    retain(4 + clock_words(*prelude_group))
    parameters = clock_parameters(data, a, b, cycle_group, prelude_group)
    retain(
        16 + clock_words(*parameters[0], *parameters[1], parameters[2], *parameters[3])
    )
    source.require_active()
    if source.export_revision() != revision:
        raise PermissionError("CRT clock source changed during construction")
    return CRTWeightedClock(source, revision, data, *parameters)


class ClockParameters(NamedTuple):
    scale: tuple[int, int]
    constant: tuple[int, int]
    denominator: int
    geometric: tuple[int, int]
    lower_digits: int
    upper_digits: int
    cycle_group: GroupingAction
    origin_group: tuple[int, int, int]


def clock_parameters(
    data: GuardedCycle,
    a: Fraction,
    b: Fraction,
    cycle_group: GroupingAction,
    prelude_group: tuple[int, int, int],
) -> ClockParameters:
    """Calculate exact thresholds from the contracted source action."""
    if a <= 0 or b < 0:
        raise PermissionError("CRT cycle has invalid chronological weight")
    geometric = a / (10**PERIOD - 1)
    den = lcm(data.denominator, geometric.denominator)
    first = a * 10**ORIGIN_EXPONENT
    upper = Fraction(ORIGIN_INDEX) + first + b
    lower_digits = max(0, len(str(first.numerator)) - len(str(first.denominator)) - 1)
    upper_digits = max(0, len(str(upper.numerator)) - len(str(upper.denominator)) + 2)
    if first < 10**lower_digits or upper > 10**upper_digits:
        raise ArithmeticError("CRT cycle length bound failed")
    # Direct phase bracket below uses 0 < I(h) < 10**(10+924h).
    if geometric + Fraction(ORIGIN_INDEX + b, 10**ORIGIN_EXPONENT) >= 1:
        raise ArithmeticError("CRT origin cannot use direct physical phase bracket")
    return ClockParameters(
        (a.numerator, a.denominator),
        (b.numerator, b.denominator),
        den,
        (geometric.numerator, geometric.denominator),
        lower_digits,
        upper_digits,
        cycle_group,
        prelude_group,
    )


def phase_arcs(data: GuardedCycle, phase: int, work: Charge) -> list[SectorArc]:
    result: list[SectorArc] = []
    cover = data.arc_cover[phase % AXES[0]]
    work(len(cover))
    arcs = data.arcs
    for arc_number in cover:
        if isinstance(arcs, PackedSectorArcs):
            guard = arcs.guard_at(arc_number)
            if not guard_contains(data.nodes, guard, phase):
                continue
            arc, _ = arcs.row_at(arc_number)
        else:
            arc, guard = arcs[arc_number]
            if not guard_contains(data.nodes, guard, phase):
                continue
        if phase % PERIOD != 0 or _before_origin(arc.chart) == (phase == PERIOD):
            result.append(arc)
    result.sort(key=lambda arc: chart_order(arc.chart))
    if not result:
        raise PermissionError("CRT phase lacks an admitted source action")
    return result


def read_admitted_arc(
    data: GuardedCycle,
    arc: SectorArc,
    phase: int,
    physical: int,
    source: IndexedSourceCycle,
    work: Charge,
    bits: Charge,
) -> Sector:
    """Bind a predicted local action to its actual source-owned recipe."""
    graph_key = (phase, chart_order(arc.chart))
    work(max(1, len(data.graph).bit_length()))
    ci = (
        bisect_right(
            data.graph, graph_key, key=lambda item: (item[0], chart_order(item[1]))
        )
        - 1
    )
    if ci < 0:
        raise PermissionError("CRT sector has no canonical fork action")
    source.ledger.bump(keys.COMMA_CRT_GRAPH_ACTION_BINDINGS, 1)
    roots: list[Chart] = []
    work(len(data.starts))
    for pos, guard in data.starts:
        if (
            guard_contains(data.nodes, guard, phase)
            and (phase % PERIOD != 0 or _before_origin(pos) == (phase == PERIOD))
            and chart_order(pos) <= chart_order(arc.chart)
        ):
            roots.append(pos)
    if not roots:
        raise PermissionError("CRT selected sector has no authenticated round root")
    pos = max(roots, key=chart_order)
    key: SectorKey = (physical % PERIOD, (pos[0], pos[1], 0, pos[2]))
    steps, programs = source.clock_round(key, work)
    for step, sector in validated_descriptor_sectors(steps, programs, physical, work):
        if (step.source[0], step.source[1], step.source[3]) != arc.chart:
            continue
        native = None
        if environ.get("NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC") == "1":
            from number_compiler.sequences.comma.native_tile_receiver import (
                native_decimal_kernel,
            )

            native = weighted_arc_callable(native_decimal_kernel())
        if native is None:
            check_a, check_b = clock_sector(sector, physical, work, bits)
        else:
            check_a, check_b = native_sector_clock(
                native, step, sector, physical, work, bits
            )
            source.ledger.bump(keys.COMMA_WEIGHTED_NATIVE_ARCS)
        if (check_a, check_b + 1) != (arc.scale, arc.constant):
            raise PermissionError(
                "CRT selected affine clock differs from admitted recipe"
            )
        length = 10 // gcd(sector.leading, 10)
        partial = sector.germ_duration % length
        if (arc.cycles_scale, arc.cycles_constant, arc.prefix) != (
            check_a / length,
            (check_b - partial) / length,
            partial,
        ):
            raise PermissionError("CRT selected grouping differs from admitted recipe")
        if sector.headroom - sector.germ_displacement[-1] != arc.terminal_headroom:
            raise PermissionError("CRT selected terminal differs from admitted recipe")
        if arc.fork is not None:
            from number_compiler.sequences.comma.crt_graph_fork import graph_fork

            fork = graph_fork(data, ci)
            row = fork.row
            if (
                step.action != "Stop"
                or row.fork != arc.fork
                or (row.phase + row.crossings) % PERIOD != physical % PERIOD
                or not fork.root_phase <= phase <= fork.stop_phase
                or chart_order(arc.chart) >= chart_order(fork.next_chart)
                or (
                    phase == fork.root_phase
                    and chart_order(arc.chart) < chart_order(fork.root_chart)
                )
            ):
                raise PermissionError(
                    "CRT selected ordered fork differs from its admitted class"
                )
            check_fork(sector, physical, row, work)
        else:
            target = step.successor
            if (
                target is None
                or (target[0], target[1], target[3]) != arc.target
                or target[2] != arc.advance
            ):
                raise PermissionError(
                    "CRT selected crossing differs from its admitted chart"
                )
        return sector
    raise PermissionError("CRT selected chart not found in admitted recipe")
