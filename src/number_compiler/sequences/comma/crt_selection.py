"""Authenticated point selection over the checked CRT source graph."""

from __future__ import annotations

from collections.abc import Sequence
from contextlib import nullcontext
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.crt_source_geometry import SectorArc
from number_compiler.sequences.comma.crt_weighted_clock import (
    Charge,
    CRTContraction,
    CRTWeightedClock,
    GroupingAction,
    phase_arcs,
    read_admitted_arc,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    Sector,
    SignedSourceCut,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    PERIOD,
    LocatedEntry,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.weighted_index_locator import IndexQuery

_CRT_SELECTION_ISSUER = object()


@dataclass(frozen=True, slots=True)
class CRTSelection:
    """One exact selection carried from the locator into its readout.

    The selection retains the grouping fold computed with its weighted
    prefix.  Its private seal binds both results to the source and clock that
    issued them, so the consumer need not rebuild the same contraction merely
    to compare a second copy of the same action.
    """

    cut: LocatedEntry | SignedSourceCut
    wraps: int
    phase: int
    physical: int
    arc: SectorArc
    sector: Sector
    scale: Fraction
    constant: Fraction
    grouping: GroupingAction | None
    _clock: CRTWeightedClock
    _source: IndexedSourceCycle
    _issuer: object
    _seal: tuple[object, ...]

    def _expected_seal(self) -> tuple[object, ...]:
        return (
            id(self._clock),
            id(self._source),
            self._clock.revision,
            id(self.cut),
            self.wraps,
            self.phase,
            self.physical,
            self.arc,
            id(self.sector),
            self.scale,
            self.constant,
            self.grouping,
        )

    def require_binding(
        self, clock: CRTWeightedClock, source: IndexedSourceCycle
    ) -> None:
        """Authenticate the carried action once at its consumer boundary."""
        if (
            self._issuer is not _CRT_SELECTION_ISSUER
            or self._clock is not clock
            or self._source is not source
            or self._seal != self._expected_seal()
        ):
            raise PermissionError("CRT selection lost its source-bound action")
        clock.require_binding(source)


def _issue_crt_selection(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    cut: LocatedEntry | SignedSourceCut,
    wraps: int,
    phase: int,
    physical: int,
    arc: SectorArc,
    sector: Sector,
    scale: Fraction,
    constant: Fraction,
    grouping: GroupingAction | None,
) -> CRTSelection:
    selection = CRTSelection(
        cut,
        wraps,
        phase,
        physical,
        arc,
        sector,
        scale,
        constant,
        grouping,
        clock,
        source,
        _CRT_SELECTION_ISSUER,
        (),
    )
    object.__setattr__(selection, "_seal", selection._expected_seal())
    return selection


def _group_after_arcs(
    group: GroupingAction,
    arcs: Sequence[SectorArc],
    factor: int,
    advance: int,
) -> GroupingAction:
    cycles_scale = (
        group.cycles_scale
        + sum((arc.cycles_scale for arc in arcs), Fraction(0)) * factor
    )
    cycles_constant = group.cycles_constant + sum(
        (arc.cycles_constant for arc in arcs), Fraction(0)
    )
    return GroupingAction(
        (cycles_scale.numerator, cycles_scale.denominator),
        (cycles_constant.numerator, cycles_constant.denominator),
        group.prefix + sum(arc.prefix for arc in arcs),
        group.seams + len(arcs),
        advance,
    )


def locate_crt_selection(
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    query: IndexQuery,
    work: Charge,
    bits: Charge,
    *,
    contraction: CRTContraction | None = None,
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
    workspace = (
        source.clock_workspace(nodes=24_576) if contraction is None else nullcontext()
    )
    with workspace:
        # The bracket has at most three exponent positions, independent
        # of the CRT circle size. Contract its lower endpoint once, then
        # transport adjacent weight differences on those demanded positions.
        active_contraction = (
            CRTContraction(data, work, bits) if contraction is None else contraction
        )
        if active_contraction.data is not data:
            raise PermissionError("CRT contraction belongs to a different graph")
        a, b = active_contraction.prefix(lower)
        group = (
            active_contraction.group_prefix(lower) if contraction is not None else None
        )
        if not reached(h, a, b):
            raise ArithmeticError("CRT phase lower bound escaped the guard")
        for phase in range(lower, upper + 1):
            arcs = phase_arcs(data, phase, work)
            end_a = a + sum(
                (arc.scale for arc in arcs), Fraction(0)
            ) * active_contraction.power(phase)
            end_b = b + sum((arc.constant for arc in arcs), Fraction(0))
            if not reached(h, end_a, end_b):
                break
            a, b = end_a, end_b
            if group is not None:
                group = _group_after_arcs(
                    group, arcs, active_contraction.power(phase), phase + 1
                )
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
            if group is not None:
                group = _group_after_arcs(group, (arc,), factor, phase)
            continue
        sector = read_admitted_arc(data, arc, phase, physical, source, work, bits)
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
                selection = _issue_crt_selection(
                    clock,
                    source,
                    cut,
                    h,
                    phase,
                    physical,
                    arc,
                    sector,
                    a,
                    b,
                    group,
                )
                if contraction is None:
                    source.ledger.bump(
                        keys.COMMA_CRT_WEIGHT_CONTRACTIONS,
                        active_contraction.calls,
                    )
                return selection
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
        selection = _issue_crt_selection(
            clock,
            source,
            signed_cut,
            h,
            phase,
            physical,
            arc,
            sector,
            a,
            b,
            group,
        )
        if contraction is None:
            source.ledger.bump(
                keys.COMMA_CRT_WEIGHT_CONTRACTIONS, active_contraction.calls
            )
        return selection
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
