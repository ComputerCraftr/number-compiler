"""Structural and cache-partition guards for relative CRT prefix actions."""

import pytest

from number_compiler.resources.process_cache import ProcessCache
from number_compiler.sequences.comma.crt_ordered_prefix_cache import (
    ORDERED_PREFIX_WIRE_KIND,
    decode_ordered_prefix_table,
    entry_fork_span,
    ordered_prefix_use,
)
from number_compiler.sequences.comma.crt_source_geometry import Chart, SectorArc
from number_compiler.sequences.comma.source_cycle_file_revision import FileRevision


class _Source:
    def __init__(
        self,
        artifact_sha256: str,
        revision: FileRevision,
        clock_cache: ProcessCache,
    ) -> None:
        self.artifact_sha256 = artifact_sha256
        self.revision = revision
        self.clock_cache: ProcessCache | None = clock_cache

    def require_active(self) -> None:
        return None

    def export_revision(self) -> FileRevision:
        return self.revision


class _Clock:
    def __init__(self, revision: FileRevision) -> None:
        self.revision = revision


def _arc(
    chart: Chart,
    target: Chart | None,
    *,
    fork: int | None = None,
    advance: int = 0,
) -> SectorArc:
    return SectorArc(
        chart, target, fork, advance, (1, 1), (1, 1), 12, (0, 1), (0, 1), 0
    )


def _no_charge(_amount: int) -> None:
    return None


def test_entry_fork_span_uses_guarded_structure_not_catalogue_positions() -> None:
    arcs = (
        _arc(("Entry", 2, 17), ("Entry", 3, 42)),
        _arc(("Entry", 3, 42), ("Entry", 4, 11)),
        _arc(("Entry", 4, 11), None, fork=5, advance=1),
    )

    result = entry_fork_span(arcs)

    assert result == (arcs, 0)
    assert entry_fork_span((arcs[0]._replace(advance=1), *arcs[1:])) is None
    assert (
        entry_fork_span((arcs[0], _arc(("Near", 3, 1), None, fork=4), *arcs[1:]))
        is None
    )


def test_prefix_partition_rejects_changed_source_identity_and_revision() -> None:
    cache = ProcessCache()
    revision: FileRevision = (4, 5, 6, 7, 8)
    arcs = (
        _arc(("Entry", 2, 17), ("Entry", 3, 42)),
        _arc(("Entry", 3, 42), ("Entry", 4, 11)),
        _arc(("Entry", 4, 11), None, fork=5, advance=1),
    )
    try:
        source = _Source("source-sha", revision, cache)
        clock = _Clock(revision)
        cold = ordered_prefix_use(source, clock, arcs, _no_charge, _no_charge)
        warm = ordered_prefix_use(source, clock, arcs, _no_charge, _no_charge)
        assert cold is not None and not cold.cache_hit
        assert warm is not None and warm.cache_hit
        assert warm.table == cold.table

        changed_revision: FileRevision = (4, 5, 6, 7, 9)
        foreign_sources = (
            _Source("source-sha", changed_revision, cache),
            _Source("other-sha", revision, cache),
        )
        for foreign_source in foreign_sources:
            foreign = ordered_prefix_use(
                foreign_source,
                _Clock(foreign_source.revision),
                arcs,
                _no_charge,
                _no_charge,
            )
            assert foreign is not None and not foreign.cache_hit
        warm_again = ordered_prefix_use(source, clock, arcs, _no_charge, _no_charge)
        assert warm_again is not None and warm_again.cache_hit
    finally:
        cache.reset()


def test_prefix_decoder_rejects_zero_denominator_before_fraction_creation() -> None:
    with pytest.raises(PermissionError, match="invalid denominator"):
        decode_ordered_prefix_table(
            (ORDERED_PREFIX_WIRE_KIND, ((0, 0, 0, 1),)),
            1,
            work=lambda _: None,
            bits=lambda _: None,
        )
