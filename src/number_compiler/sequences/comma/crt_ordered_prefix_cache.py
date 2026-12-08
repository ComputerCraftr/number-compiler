"""Share source-bound relative Entry-to-fork actions across CRT selections."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Final, Protocol

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    is_exact_object_tuple,
)
from number_compiler.resources.process_cache import (
    MISSING,
    ImmutableValue,
)
from number_compiler.sequences.comma.crt_source_geometry import Chart, SectorArc
from number_compiler.sequences.comma.domain import canonical_entry_coordinate
from number_compiler.sequences.comma.source_cycle_file_revision import FileRevision
from number_compiler.sequences.comma.source_cycle_index import INDEX_SHA256

if TYPE_CHECKING:
    from number_compiler.resources.process_cache import ProcessCache


class OrderedPrefixSource(Protocol):
    """Minimal source authority consumed by the relative-prefix cache."""

    artifact_sha256: str

    @property
    def clock_cache(self) -> ProcessCache | None: ...

    def require_active(self) -> None: ...

    def export_revision(self) -> FileRevision | None: ...


class OrderedPrefixClock(Protocol):
    """Clock revision used to partition one source's checked action rows."""

    @property
    def revision(self) -> FileRevision: ...


_CACHE_NAMESPACE: Final[str] = "comma-crt-relative-entry-fork-prefix"
_CACHE_VERSION: Final[str] = "ordered-guarded-span-v3"
_CACHE_KEY: Final[str] = "ordered-entry-fork-span"
ORDERED_PREFIX_WIRE_KIND: Final[str] = "ordered-entry-fork-prefix-v4"
_CACHE_ISSUER = object()
_MAX_SPAN_ARCS: Final[int] = 9
_MIN_SPAN_ARCS: Final[int] = 3
_Charge = Callable[[int], None]


@dataclass(frozen=True, slots=True)
class RelativePrefix:
    """Cumulative elapsed affine action at one span boundary."""

    elapsed_scale_parts: tuple[int, int]
    elapsed_constant_parts: tuple[int, int]

    @property
    def elapsed_scale(self) -> Fraction:
        return Fraction(*self.elapsed_scale_parts)

    @property
    def elapsed_constant(self) -> Fraction:
        return Fraction(*self.elapsed_constant_parts)


@dataclass(frozen=True, slots=True)
class OrderedPrefixUse:
    """A checked ordered span in the current phase's action sequence."""

    path: tuple[SectorArc, ...]
    start_index: int
    table: tuple[RelativePrefix, ...]
    cache_hit: bool

    @property
    def end_index(self) -> int:
        return self.start_index + len(self.path)


def _arc_record(arc: SectorArc) -> tuple[ImmutableValue, ...]:
    target: ImmutableValue = (
        None if arc.target is None else (arc.target[0], arc.target[1], arc.target[2])
    )
    return (
        (arc.chart[0], arc.chart[1], arc.chart[2]),
        target,
        arc.fork,
        arc.advance,
        arc.scale_parts,
        arc.constant_parts,
        arc.terminal_headroom,
    )


def _normalized_entry(chart: Chart) -> bool:
    kind, sector, coordinate = chart
    return kind == "Entry" and canonical_entry_coordinate(sector, coordinate)


def entry_fork_span(
    arcs: Sequence[SectorArc], work: _Charge = lambda _amount: None
) -> tuple[tuple[SectorArc, ...], int] | None:
    """Find a contiguous, guarded, no-growth Entry chain ending at a fork."""
    for start, first in enumerate(arcs):
        work(1)
        if not _normalized_entry(first.chart):
            continue
        path = [first]
        seen = {first.chart}
        while len(path) <= _MAX_SPAN_ARCS:
            work(1)
            current = path[-1]
            if current.target is None:
                if (
                    current.fork is not None
                    and current.fork >= 1
                    and current.advance in (0, 1)
                    and len(path) >= _MIN_SPAN_ARCS
                ):
                    return tuple(path), start
                break
            if current.fork is not None or current.advance != 0:
                break
            next_index = start + len(path)
            if next_index >= len(arcs):
                break
            following = arcs[next_index]
            if (
                current.target != following.chart
                or not _normalized_entry(following.chart)
                or following.chart in seen
            ):
                break
            path.append(following)
            seen.add(following.chart)
        # A span longer than the fixed sector bound is not an admitted template.
    return None


def _prefix_table(
    path: Sequence[SectorArc],
    *,
    work: _Charge,
    bits: _Charge,
) -> tuple[RelativePrefix, ...]:
    elapsed_scale = Fraction(0)
    elapsed_constant = Fraction(0)
    result: list[RelativePrefix] = []
    for arc in path:
        work(1)
        bits(
            sum(
                value.bit_length()
                for pair in (
                    arc.scale_parts,
                    arc.constant_parts,
                )
                for value in pair
            )
            + 8
        )
        result.append(
            RelativePrefix(
                (elapsed_scale.numerator, elapsed_scale.denominator),
                (elapsed_constant.numerator, elapsed_constant.denominator),
            )
        )
        elapsed_scale += arc.scale
        elapsed_constant += arc.constant
    result.append(
        RelativePrefix(
            (elapsed_scale.numerator, elapsed_scale.denominator),
            (elapsed_constant.numerator, elapsed_constant.denominator),
        )
    )
    return tuple(result)


def _encode_table(table: Sequence[RelativePrefix]) -> tuple[ImmutableValue, ...]:
    return (
        ORDERED_PREFIX_WIRE_KIND,
        tuple(
            (
                row.elapsed_scale_parts[0],
                row.elapsed_scale_parts[1],
                row.elapsed_constant_parts[0],
                row.elapsed_constant_parts[1],
            )
            for row in table
        ),
    )


def decode_ordered_prefix_table(
    value: object,
    expected_rows: int,
    *,
    work: _Charge,
    bits: _Charge,
) -> tuple[RelativePrefix, ...]:
    if (
        not is_exact_object_tuple(value)
        or len(value) != 2
        or value[0] != ORDERED_PREFIX_WIRE_KIND
        or not is_exact_object_tuple(value[1])
        or len(value[1]) != expected_rows
    ):
        raise PermissionError("shared Comma ordered prefix has an invalid shape")
    rows: list[RelativePrefix] = []
    for raw in value[1]:
        if not is_exact_integer_tuple(raw) or len(raw) != 4:
            raise PermissionError("shared Comma ordered prefix has invalid values")
        denominators = (raw[1], raw[3])
        if any(denominator <= 0 for denominator in denominators):
            raise PermissionError("shared Comma ordered prefix has invalid denominator")
        work(1)
        bits(sum(value.bit_length() for value in raw) + 8)
        fractions = (Fraction(raw[0], raw[1]), Fraction(raw[2], raw[3]))
        if any(
            (value.numerator, value.denominator) != pair
            for value, pair in zip(
                fractions,
                (raw[:2], raw[2:4]),
                strict=True,
            )
        ):
            raise PermissionError("shared Comma ordered prefix is not canonical")
        rows.append(
            RelativePrefix(
                (raw[0], raw[1]),
                (raw[2], raw[3]),
            )
        )
    return tuple(rows)


def _source_key(
    artifact_sha256: str, revision: FileRevision
) -> tuple[ImmutableValue, ...]:
    return (artifact_sha256, INDEX_SHA256, *revision)


def ordered_prefix_use(
    source: OrderedPrefixSource,
    clock: OrderedPrefixClock,
    arcs: Sequence[SectorArc],
    work: _Charge,
    bits: _Charge,
) -> OrderedPrefixUse | None:
    """Reuse an exact current-phase action span, without caching occurrence ports."""
    found = entry_fork_span(arcs, work)
    if found is None:
        return None
    path, start = found
    cache = source.clock_cache
    if cache is None or not cache.enabled:
        return None
    # Charge the structural guard and shallow cache key before allocating either.
    work(2 * len(path) + 1)
    source.require_active()
    key: tuple[ImmutableValue, ...] = (
        _CACHE_KEY,
        tuple(_arc_record(arc) for arc in path),
    )
    try:
        lease = cache.acquire(
            _CACHE_NAMESPACE,
            _CACHE_VERSION,
            _source_key(source.artifact_sha256, clock.revision),
        )
    except BlockContextBudgetExceeded:
        return None

    with lease:
        stored = lease.get_issued(key, _CACHE_ISSUER)
        if stored is MISSING:
            table = _prefix_table(path, work=work, bits=bits)
            try:
                lease.put_issued(key, _encode_table(table), _CACHE_ISSUER)
            except BlockContextBudgetExceeded:
                pass
            return OrderedPrefixUse(path, start, table, False)
        table = decode_ordered_prefix_table(stored, len(path) + 1, work=work, bits=bits)
        source.require_active()
        if source.export_revision() != clock.revision:
            raise PermissionError("source changed during ordered-prefix reuse")
        return OrderedPrefixUse(path, start, table, True)
