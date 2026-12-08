"""Structural and cache-partition guards for relative CRT prefix actions."""

import pytest

from number_compiler.resources.process_cache import MISSING, ProcessCache
from number_compiler.sequences.comma.crt_ordered_prefix_cache import (
    _CACHE_ISSUER,
    _CACHE_KEY,
    _CACHE_NAMESPACE,
    _CACHE_VERSION,
    _CACHE_WIRE,
    _decode_table,
    _entry_fork_span,
    _source_key,
)
from number_compiler.sequences.comma.crt_source_geometry import Chart, SectorArc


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


def test_entry_fork_span_uses_guarded_structure_not_catalogue_positions() -> None:
    arcs = (
        _arc(("Entry", 2, 17), ("Entry", 3, 42)),
        _arc(("Entry", 3, 42), ("Entry", 4, 11)),
        _arc(("Entry", 4, 11), None, fork=5, advance=1),
    )

    result = _entry_fork_span(arcs)

    assert result == (arcs, 0)
    assert _entry_fork_span((arcs[0]._replace(advance=1), *arcs[1:])) is None
    assert (
        _entry_fork_span((arcs[0], _arc(("Near", 3, 1), None, fork=4), *arcs[1:]))
        is None
    )


def test_prefix_partition_rejects_changed_source_identity_and_revision() -> None:
    cache = ProcessCache()
    revision = (4, 5, 6, 7, 8)
    same_source = _source_key("source-sha", revision)
    changed_revision = _source_key("source-sha", (4, 5, 6, 7, 9))
    changed_source = _source_key("other-sha", revision)
    key = (_CACHE_KEY, ("ordered-span",))
    payload = (_CACHE_WIRE, ((0, 1, 0, 1),))
    try:
        with cache.acquire(_CACHE_NAMESPACE, _CACHE_VERSION, same_source) as lease:
            lease.put_issued(key, payload, _CACHE_ISSUER)
        for foreign_partition in (changed_revision, changed_source):
            with cache.acquire(
                _CACHE_NAMESPACE, _CACHE_VERSION, foreign_partition
            ) as lease:
                assert lease.get_issued(key, _CACHE_ISSUER) is MISSING
        with cache.acquire(_CACHE_NAMESPACE, _CACHE_VERSION, same_source) as lease:
            assert lease.get_issued(key, _CACHE_ISSUER) == payload
    finally:
        cache.reset()


def test_prefix_decoder_rejects_zero_denominator_before_fraction_creation() -> None:
    with pytest.raises(PermissionError, match="invalid denominator"):
        _decode_table(
            (_CACHE_WIRE, ((0, 0, 0, 1),)),
            1,
            work=lambda _: None,
            bits=lambda _: None,
        )
