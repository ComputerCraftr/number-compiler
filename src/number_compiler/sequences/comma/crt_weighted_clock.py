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
from collections.abc import Callable, Sequence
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
    SignedSourceCut,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
    PERIOD,
    ClockAction,
    IndexQuery,
    LocatedEntry,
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


def _contains(nodes: Sequence[RadixNode | None], guard: int, phase: int) -> bool:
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
    arcs: tuple[tuple[SectorArc, int], ...]
    starts: tuple[tuple[Chart, int], ...]
    graph: tuple[tuple[int, Chart], ...]
    terms: tuple[tuple[int, int, int], ...]
    denominator: int
    wrap_scale: int
    wrap_constant: int
    group_terms: tuple[tuple[int, int, int, int, int], ...]
    group_wrap: tuple[int, int, int, int]


def _solve(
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

    def union(old: int, new: int) -> int:
        return m.combine(True, old, new)

    def add(chart: Chart, guard: int) -> None:
        old = known.get(chart, 0)
        if m.combine(False, old, guard):
            raise PermissionError("CRT closure revisits a physical chart")
        if chart not in known:
            scratch.hold(2)
        known[chart] = union(old, guard)
        if chart not in pending:
            queues[chart[1]].append(chart)
            scratch.hold(2)
            pending[chart] = guard
        else:
            pending[chart] = union(pending[chart], guard)

    def root(chart: Chart, guard: int) -> None:
        if chart not in starts:
            scratch.hold(2)
        starts[chart] = union(starts.get(chart, 0), guard)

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
                    arcs[arc] = union(arcs.get(arc, 0), selected)
                    if arc.target is None:
                        if not arc.fork:
                            raise PermissionError(
                                "admitted CRT live section reaches a landmine"
                            )
                        if m.combine(False, stops.get(arc.fork, 0), selected):
                            raise PermissionError("CRT closure repeats a fork")
                        stops[arc.fork] = union(stops.get(arc.fork, 0), selected)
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
        expected[row.digit] = union(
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
    group_wrap = (0, 0, 0, 0)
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
        if _before_origin(arc.chart) and _contains(m.nodes, guard, 0):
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
    cost = (
        16
        + 2 * len(live)
        + 7 * len(arcs)
        + 2 * len(starts)
        + 2 * len(graph)
        + 3 * len(terms)
        + 5 * len(terms)
    )
    retain(cost)
    for u in sorted(live):
        axis, children = m.get(u)
        remap[u] = len(nodes)
        nodes.append((axis, tuple(remap[v] for v in children)))
    result = GuardedCycle(
        tuple(nodes),
        tuple((a, remap[g]) for a, g in arcs.items()),
        tuple((c, remap[g]) for c, g in starts.items()),
        tuple(graph),
        tuple((remap[g], values[0], values[1]) for g, values in terms.items()),
        den,
        wrap_a,
        wrap_b,
        tuple((remap[g], *values[2:]) for g, values in terms.items()),
        group_wrap,
    )
    report("comma_crt_seam_geometries", len(geometry.seams))
    report("comma_crt_projected_bindings", len(geometry.bindings))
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
        if u == 1:
            self.work(1)
            return (self.power(stride * length) - 1) // (self.power(stride) - 1), length
        key = (u, stride, frame.offset % self.period(u), length)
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

    def _sum_channels(
        self,
        phase: int,
        terms: Sequence[tuple[int, ...]],
        wrap: tuple[int, ...],
    ) -> list[int]:
        # Contract the shared guard and transport the wrap in physical order.
        if not 0 <= phase <= PERIOD + 1:
            raise ValueError("CRT prefix outside its circle")
        totals = [0] * len(wrap)
        if phase == 0:
            return totals
        for guard, *weights in terms:
            self.work(1)
            weight, count = self.moment(guard, 1, 0, min(phase, PERIOD))
            totals[0] += weights[0] * weight
            for channel, coefficient in enumerate(weights[1:], start=1):
                totals[channel] += coefficient * count
        # The phase-zero sources below the physical origin belong to the
        # next revolution. Move their exact affine cocycle.
        for channel, coefficient in enumerate(wrap):
            totals[channel] -= coefficient
        if phase > PERIOD:
            totals[0] += wrap[0] * self.power(PERIOD)
            for channel, coefficient in enumerate(wrap[1:], start=1):
                totals[channel] += coefficient
        return totals

    def prefix(self, phase: int) -> tuple[Fraction, Fraction]:
        a, b = self._sum_channels(
            phase, self.data.terms, (self.data.wrap_scale, self.data.wrap_constant)
        )
        return Fraction(a, self.data.denominator), Fraction(b, self.data.denominator)

    def group_prefix(self, phase: int) -> GroupingAction:
        cycle_a, cycle_b, prefix, seams = self._sum_channels(
            phase, self.data.group_terms, self.data.group_wrap
        )
        den = self.data.denominator
        prefix_value, prefix_rem = divmod(prefix, den)
        seam_value, seam_rem = divmod(seams, den)
        if prefix_rem or seam_rem or prefix_value < 0 or seam_value < 0:
            raise ArithmeticError("CRT grouping channels did not close")
        cycles_scale = Fraction(cycle_a, den)
        cycles_constant = Fraction(cycle_b, den)
        return GroupingAction(
            (cycles_scale.numerator, cycles_scale.denominator),
            (cycles_constant.numerator, cycles_constant.denominator),
            prefix_value,
            seam_value,
            phase,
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
        if source.export_revision() != self.revision:
            raise PermissionError("CRT clock source revision changed")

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
                    sector = _read_admitted_arc(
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
        a = (self.geometric + scale) * self.denominator
        c = (
            ORIGIN_INDEX
            - self.geometric * 10**ORIGIN_EXPONENT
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
        data = _solve(
            cycle, work, CRTClockScratch(reservation), source.ledger.bump, retain
        )
    # Bound the contraction workspace, including scalar moment caches and
    # finite-circle powers. No workspace survives index selection.
    with source.clock_workspace(nodes=24_576):
        contraction = CRTContraction(data, work, bits)
        a, b = contraction.prefix(PERIOD + 1)
        cycle_group = contraction.group_prefix(PERIOD + 1)
        source.ledger.bump(keys.COMMA_CRT_WEIGHT_CONTRACTIONS, contraction.calls)
    from number_compiler.sequences.comma.crt_origin_group import origin_group

    prelude_group = origin_group(source, work, bits)
    retain(4 + clock_words(*prelude_group))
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
    retain(
        16
        + clock_words(
            a.numerator,
            a.denominator,
            b.numerator,
            b.denominator,
            den,
            geometric.numerator,
            geometric.denominator,
        )
    )
    source.require_active()
    if source.export_revision() != revision:
        raise PermissionError("CRT clock source changed during construction")
    return CRTWeightedClock(
        source,
        revision,
        data,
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
    for arc, guard in data.arcs:
        work(1)
        if phase % PERIOD == 0 and _before_origin(arc.chart) != (phase == PERIOD):
            continue
        if _contains(data.nodes, guard, phase):
            result.append(arc)
    result.sort(key=lambda arc: chart_order(arc.chart))
    if not result:
        raise PermissionError("CRT phase lacks an admitted source action")
    return result


def _read_admitted_arc(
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
    for pos, guard in data.starts:
        work(1)
        if (
            _contains(data.nodes, guard, phase)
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
            row = source.clock_cycle(work).rows[ci]
            if (
                step.action != "Stop"
                or row.fork != arc.fork
                or (row.phase + row.crossings) % PERIOD != physical % PERIOD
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


class CRTSelection(NamedTuple):
    cut: LocatedEntry | SignedSourceCut
    wraps: int
    phase: int
    physical: int
    arc: SectorArc
    sector: Sector
    scale: Fraction
    constant: Fraction


def locate_crt_selection(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    query: IndexQuery,
    work: Charge,
    bits: Charge,
) -> CRTSelection:
    """Bind the demanded chart and retain the exact selected prefix."""
    clock.require_binding(source)
    data = clock.data

    def reached(h: int, a: Fraction = Fraction(0), b: Fraction = Fraction(0)) -> bool:
        source.ledger.bump(keys.COMMA_WEIGHTED_LOCATOR_COMPARISONS, 1)
        return query.ge(clock.origin(h, a, b))

    lo = max(0, (query.length - 1 - clock.upper_digits) // PERIOD)
    hi = max(0, 1 + (query.length - 1 - clock.lower_digits) // PERIOD)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if reached(mid):
            lo = mid
        else:
            hi = mid - 1
    h = lo
    if not reached(h) or reached(h + 1):
        raise ArithmeticError("CRT inverse cycle missed its exact guard")
    exponent = ORIGIN_EXPONENT + PERIOD * h
    # Each literal increment is in [1,99]. Since I(h)<10**exponent,
    # the high index band bounds the physical exponent within a few digits.
    count = max(0, query.length - exponent)
    if count > PERIOD + 2:
        raise ArithmeticError("CRT high index band outside one cycle")
    high = query.band(exponent, count) if count else 0
    lower = max(0, len(str(high + 1)) - 1)
    upper = min(PERIOD, len(str(2 + 99 * (high + 1))) - 1)
    if lower > upper:
        raise ArithmeticError("CRT physical phase bracket is empty")
    with source.clock_workspace(nodes=24_576):
        # The bracket has at most three exponent positions, independent
        # of the CRT circle size. Contract its lower endpoint once, then
        # transport adjacent weight differences on those demanded positions.
        contraction = CRTContraction(data, work, bits)
        a, b = contraction.prefix(lower)
        source.ledger.bump(keys.COMMA_CRT_WEIGHT_CONTRACTIONS, contraction.calls)
        if not reached(h, a, b):
            raise ArithmeticError("CRT phase lower bound escaped the guard")
        for phase in range(lower, upper + 1):
            arcs = phase_arcs(data, phase, work)
            end_a = a + sum(
                (arc.scale for arc in arcs), Fraction(0)
            ) * contraction.power(phase)
            end_b = b + sum((arc.constant for arc in arcs), Fraction(0))
            if not reached(h, end_a, end_b):
                break
            a, b = end_a, end_b
        else:
            raise ArithmeticError("CRT phase upper bound escaped the guard")
    source.ledger.bump(keys.COMMA_WEIGHTED_LOCATOR_QUERIES, 1)
    source.ledger.bump(keys.COMMA_CRT_SELECTED_PHASES, 1)
    physical = exponent + phase
    factor = 10**phase
    # Bind the chosen sector and its canonical graph action before recipe I/O.
    for arc in arcs:
        end_a = a + arc.scale * factor
        end_b = b + arc.constant
        if reached(h, end_a, end_b):
            a, b = end_a, end_b
            continue
        sector = _read_admitted_arc(data, arc, phase, physical, source, work, bits)
        origin = clock.origin(h, a, b)
        if not query.ge(origin):
            raise ArithmeticError("CRT selected source starts after the index")
        if isinstance(sector, EntrySector):
            germ_constant = end_b - sector.germ_duration - 1
            if not query.ge(clock.origin(h, end_a, germ_constant + 1)):
                multiplier, remainder = divmod(sector.period, sector.cycle_length)
                if remainder:
                    raise PermissionError("CRT Entry multiplier is fractional")
                digit_phase = (
                    query.band(0, 1) - origin.residue(10)
                ) % sector.cycle_length
                beta = (
                    sector.offset
                    + sector.entry_displacement[digit_phase]
                    - multiplier * digit_phase
                )
                cut = LocatedEntry(sector, physical, origin, multiplier, beta)
                return CRTSelection(cut, h, phase, physical, arc, sector, a, b)
            origin = clock.origin(h, end_a, germ_constant)
        width = len(str(sector.germ_duration + 1))
        radix: int = 10**width
        offset: int = (query.band(0, width) - origin.residue(radix)) % radix
        if not 0 <= offset <= sector.germ_duration:
            raise ArithmeticError("CRT germ offset escaped its guard")
        displacements: tuple[int, ...] = sector.germ_displacement
        headroom: int = sector.headroom
        correction: int = displacements[offset] - headroom
        signed_cut = SignedSourceCut(sector.leading + 1, physical, correction)
        return CRTSelection(signed_cut, h, phase, physical, arc, sector, a, b)
    raise ArithmeticError("CRT clock failed to select the requested sector")


def locate_crt_source(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    query: IndexQuery,
    work: Charge,
    bits: Charge,
) -> LocatedEntry | SignedSourceCut:
    """Return the existing source cut from one authenticated CRT selection."""
    return locate_crt_selection(clock, source, query, work, bits).cut
