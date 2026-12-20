"""Exact normalized sector seams for a source-owned weighted clock."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from struct import Struct
from typing import Final, Literal, NamedTuple

from number_compiler.sequences.comma.arithmetic import (
    cycle_power_residue,
    cycle_residue_period,
    cycle_transfer,
    sector_child_increments,
)
from number_compiler.sequences.comma.cyclotomic_clock import CyclotomicClock
from number_compiler.sequences.comma.domain import canonical_entry_coordinate
from number_compiler.sequences.comma.weighted_index_locator import ORIGIN_EXPONENT

Charge = Callable[[int], None]
Chart = tuple[Literal["Entry", "Near"], int, int]


@dataclass(frozen=True, slots=True)
class _Orbit:
    length: int
    displacement: int
    prefix: tuple[int, ...]
    digits: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class _Seam:
    tick: int
    headroom: int
    target: Chart | None
    fork: int | None
    advance: int


class SectorArc(NamedTuple):
    """Immutable response: rational coefficients are stored as integer pairs."""

    chart: Chart
    target: Chart | None
    fork: int | None
    advance: int
    scale_parts: tuple[int, int]
    constant_parts: tuple[int, int]
    terminal_headroom: int
    cycles_scale_parts: tuple[int, int]
    cycles_constant_parts: tuple[int, int]
    prefix: int

    @property
    def scale(self) -> Fraction:
        return Fraction(*self.scale_parts)

    @property
    def constant(self) -> Fraction:
        return Fraction(*self.constant_parts)

    @property
    def cycles_scale(self) -> Fraction:
        return Fraction(*self.cycles_scale_parts)

    @property
    def cycles_constant(self) -> Fraction:
        return Fraction(*self.cycles_constant_parts)


# Arc records contain only finite chart geometry, residue denominators,
# ordered targets and one guard reference. They do not count occurrences.
_ARC_WIRE: Final = Struct("<19h")
_ARC_GUARD: Final = Struct("<h")
_EMPTY_CHART: Final = (-1, 0, 0)


def _pack_chart(chart: Chart | None) -> tuple[int, int, int]:
    if chart is None:
        return _EMPTY_CHART
    return int(chart[0] == "Near"), chart[1], chart[2]


def _unpack_chart(kind: int, leading: int, offset: int) -> Chart:
    if kind not in (0, 1) or not 1 <= leading <= 9 or offset < 0:
        raise PermissionError("packed CRT arc has a foreign chart")
    return ("Near" if kind else "Entry"), leading, offset


class PackedSectorArcs(bytes):
    """Immutable canonical action rows; a guarded read constructs only its arc."""

    __slots__ = ()

    def __new__(cls, wire: bytes) -> PackedSectorArcs:
        if type(wire) is not bytes:
            raise PermissionError("packed CRT arc section needs immutable bytes")
        cls.rows_for_size(len(wire))
        return super().__new__(cls, wire)

    @staticmethod
    def rows_for_size(size: int) -> int:
        if size <= 0 or size % _ARC_WIRE.size:
            raise PermissionError("packed CRT arc section has an invalid size")
        return size // _ARC_WIRE.size

    @classmethod
    def pack(cls, arcs: Iterable[tuple[SectorArc, int]]) -> PackedSectorArcs:
        return cls(
            b"".join(
                _ARC_WIRE.pack(
                    *_pack_chart(arc.chart),
                    *_pack_chart(arc.target),
                    -1 if arc.fork is None else arc.fork,
                    arc.advance,
                    *arc.scale_parts,
                    *arc.constant_parts,
                    arc.terminal_headroom,
                    *arc.cycles_scale_parts,
                    *arc.cycles_constant_parts,
                    arc.prefix,
                    guard,
                )
                for arc, guard in arcs
            )
        )

    def count_rows(self) -> int:
        return len(self) // _ARC_WIRE.size

    def _at(self, index: int) -> int:
        if not 0 <= index < self.count_rows():
            raise IndexError("packed CRT arc is outside its section")
        return index * _ARC_WIRE.size

    def guard_at(self, index: int) -> int:
        (guard,) = _ARC_GUARD.unpack_from(
            self, self._at(index) + _ARC_WIRE.size - _ARC_GUARD.size
        )
        return int(guard)

    def row_at(self, index: int) -> tuple[SectorArc, int]:
        a = _ARC_WIRE.unpack_from(self, self._at(index))
        return (
            SectorArc(
                _unpack_chart(a[0], a[1], a[2]),
                None if a[3] == -1 else _unpack_chart(a[3], a[4], a[5]),
                None if a[6] == -1 else a[6],
                a[7],
                (a[8], a[9]),
                (a[10], a[11]),
                a[12],
                (a[13], a[14]),
                (a[15], a[16]),
                a[17],
            ),
            a[18],
        )

    def iter_rows(self) -> Iterator[tuple[SectorArc, int]]:
        return (self.row_at(index) for index in range(self.count_rows()))


def _parts(value: Fraction) -> tuple[int, int]:
    return value.numerator, value.denominator


class SourceSectorGeometry:
    """Normalize by upper-boundary orbit before first-hit construction."""

    def __init__(self, work: Charge, hold: Charge) -> None:
        self.work, self.hold = work, hold
        self.orbits: dict[tuple[int, int], _Orbit] = {}
        self.seams: dict[tuple[int, int, int], _Seam] = {}
        self.bindings: dict[tuple[Chart, int], SectorArc] = {}

    def orbit(self, f: int, digit: int) -> tuple[int, _Orbit]:
        a = digit % gcd(f, 10)
        key = (f, a)
        result = self.orbits.get(key)
        if result is None:
            self.work(10)
            transfer = cycle_transfer(f, a)
            prefix = [0]
            digits = tuple((a + j * f) % 10 for j in range(transfer.period))
            for d in digits[:-1]:
                prefix.append(prefix[-1] + 10 * d + f)
            self.hold(5)
            result = _Orbit(
                transfer.period, transfer.displacement, tuple(prefix), digits
            )
            self.orbits[key] = result
        return a, result

    def period(self, chart: Chart) -> int:
        kind, f, x = chart
        if kind == "Near":
            return 1
        _, orbit = self.orbit(f, x % 10)
        return cycle_residue_period(orbit.displacement)

    def physical_arc(
        self, chart: Chart, exponent: int, scale: int
    ) -> tuple[SectorArc, Fraction]:
        """Evaluate a projected sector action at its current physical scale."""
        slot = (exponent - ORIGIN_EXPONENT) % self.period(chart)
        arc = self.arc(chart, slot)
        return arc, arc.scale * scale + arc.constant

    @staticmethod
    def seam(f: int, tick: int, headroom: int) -> _Seam:
        if not 1 <= headroom <= 540:
            raise ArithmeticError("CRT first hit has invalid headroom")
        inc = sector_child_increments(f, (-headroom) % 10, headroom)
        if len(inc) == 2:
            return _Seam(tick, headroom, None, f + 1, 0)
        if not inc:
            return _Seam(tick, headroom, None, 0, 0)
        if len(inc) != 1 or inc[0] < headroom:
            raise ArithmeticError("CRT first hit stopped before the seam")
        target: Chart = ("Entry", f % 9 + 1, inc[0] - headroom)
        if not canonical_entry_coordinate(target[1], target[2]):
            raise ArithmeticError("CRT first hit has invalid receiving chart")
        return _Seam(tick, headroom, target, None, int(f == 9))

    def arc(self, chart: Chart, slot: int) -> SectorArc:
        # This key is an *already projected* receiving slot, not raw phase.
        key = (chart, slot)
        found = self.bindings.get(key)
        if found is not None:
            return found
        self.work(2)
        kind, f, x = chart
        if kind == "Entry" and not canonical_entry_coordinate(f, x):
            raise ValueError("invalid CRT Entry coordinate")
        if kind == "Near" and not 1 <= x <= 540:
            raise ValueError("invalid CRT Near coordinate")
        if not 0 <= slot < self.period(chart):
            raise ValueError("unprojected CRT slot")
        if kind == "Near" and x <= int(f < 9):
            # The actual source already lies beyond the strict-run threshold.
            # No preceding terminal may be substituted for this immediate seam.
            immediate_seam = self.seam(f, 0, x)
            result = SectorArc(
                chart,
                immediate_seam.target,
                immediate_seam.fork,
                immediate_seam.advance,
                (0, 1),
                (1, 1),
                x,
                (0, 1),
                (0, 1),
                0,
            )
        else:
            z = x if kind == "Entry" else -x
            digit = z % 10
            a, orbit = self.orbit(f, digit)
            L, D = orbit.length, orbit.displacement
            j = orbit.digits.index(digit)
            M, remainder = divmod(D, L)
            if remainder:
                raise ArithmeticError("CRT sector multiplier is fractional")
            R = (
                cycle_power_residue(
                    D, CyclotomicClock.from_phase(ORIGIN_EXPONENT + slot)
                )
                if kind == "Entry"
                else 0
            )
            # y = b+kD+A_j is the orbit in coordinates relative to the
            # upper boundary.  Translation by R coarsens the CRT/source frame.
            b = (z - R - orbit.prefix[j]) % D
            identity = (f, a, b)
            seam = self.seams.get(identity)
            if seam is None:
                self.work(L)
                # Least threshold hit over the bounded digit orbit, not a walk.
                eps = int(f < 9)
                first = min(
                    -((b + A + eps) // D) * L + i for i, A in enumerate(orbit.prefix)
                )
                tick = first - 1
                q, i = divmod(tick, L)
                seam = self.seam(f, tick, -(b + q * D + orbit.prefix[i]))
                self.hold(2)
                self.seams[identity] = seam
            start = ((z - R - b - orbit.prefix[j]) // D) * L + j
            if (z - R - b - orbit.prefix[j]) % D:
                raise ArithmeticError("CRT orbit transport does not close")
            scale = Fraction(1, M) if kind == "Entry" else Fraction(0)
            constant = Fraction(seam.tick - start + 1) - Fraction(R, M)
            if scale == 0 and constant <= 0:
                raise ArithmeticError("CRT Near action does not progress")
            result = SectorArc(
                chart,
                seam.target,
                seam.fork,
                seam.advance,
                _parts(scale),
                _parts(constant),
                seam.headroom,
                _parts(Fraction(1, D) if kind == "Entry" else Fraction(0)),
                _parts(Fraction((seam.tick - start) // L) - Fraction(R, D)),
                (seam.tick - start) % L,
            )
        # The retained action carries two additional exact grouping fractions.
        self.hold(7)
        self.bindings[key] = result
        return result
