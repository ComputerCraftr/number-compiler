"""Lazy derived clock geometry bound to the existing source-cycle index."""

from __future__ import annotations

import json
from hashlib import sha256
from typing import TYPE_CHECKING, Final, cast
from zlib import decompressobj

from number_compiler.sequences.comma.crt_source_geometry import Chart, SectorArc
from number_compiler.sequences.comma.crt_weighted_clock import (
    Charge,
    ClockParameters,
    CRTWeightedClock,
    GroupingAction,
    GuardedCycle,
)
from number_compiler.sequences.comma.weighted_index_locator import clock_words

if TYPE_CHECKING:
    from importlib.resources.abc import Traversable

    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.source_cycle_file_revision import FileRevision

PREPARED_ASSET: Final = "kernels/comma_source_cycle_v4.crt"
PREPARED_WIRE_LIMIT: Final = 98_304
PREPARED_RAW_LIMIT: Final = 491_520
PREPARED_SCHEMA: Final = "comma-crt-guard-closure-v2"


def prepared_payload(wire: bytes) -> bytes:
    """Bound decompression before accepting the registered wire."""
    if not 0 < len(wire) <= PREPARED_WIRE_LIMIT:
        raise PermissionError("prepared CRT index has a foreign size")
    decoder = decompressobj()
    raw = decoder.decompress(wire, PREPARED_RAW_LIMIT + 1)
    if len(raw) > PREPARED_RAW_LIMIT or not decoder.eof or decoder.unused_data:
        raise PermissionError("prepared CRT index has a foreign envelope")
    return raw


def encode_prepared(
    asset_digest: str, data: GuardedCycle, parameters: ClockParameters
) -> bytes:
    """Serialize only canonical action support and exact affine coefficients."""
    return json.dumps(
        [
            PREPARED_SCHEMA,
            asset_digest,
            (
                data.nodes,
                data.arcs,
                data.starts,
                data.graph,
                data.denominator,
                data.terms,
                data.arc_cover,
                data.wrap,
            ),
            parameters,
        ],
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("ascii")


def load_prepared_clock(
    path: Traversable,
    checksum: bytes,
    source: IndexedSourceCycle,
    revision: FileRevision,
    work: Charge,
    retain: Charge,
) -> CRTWeightedClock:
    """Load the exact derived receipt, never an independently supplied proof."""
    try:
        with path.open("rb") as handle:
            size = handle.seek(0, 2)
            if not 0 < size <= PREPARED_WIRE_LIMIT:
                raise PermissionError("prepared CRT index has a foreign size")
            handle.seek(0)
            with source.clock_workspace(nodes=(size + 7) // 8):
                wire = handle.read(size + 1)
                if len(wire) != size or sha256(wire).digest() != checksum:
                    raise PermissionError(
                        "prepared CRT index digest differs from admission"
                    )
    except OSError as error:
        raise PermissionError("registered prepared CRT index is missing") from error

    with source.clock_workspace(nodes=(size + PREPARED_RAW_LIMIT + 7) // 8):
        raw = prepared_payload(wire)
        work(1 + (len(raw) + 65535) // 65536)
        schema, asset, data_raw, clock_raw = json.loads(raw)
        if schema != PREPARED_SCHEMA or asset != source.artifact_sha256:
            raise PermissionError("prepared CRT index has a different source binding")
        nodes, arcs, starts, graph, den, terms, cover, wrap = data_raw
        # The authenticated deterministic index generator fixes this schema.
        # The arrays below are guard and action classes, not occurrence rows.
        cost = (
            16
            + 2 * (len(nodes) - 2)
            + 7 * len(arcs)
            + 2 * len(starts)
            + 2 * len(graph)
            + 8 * sum(len(group) for group in terms)
            + sum(len(group) for group in cover)
        )
        retain(cost)
        work(len(nodes) + len(arcs) + len(terms))
        geometry = GuardedCycle(
            tuple(
                None if node is None else (node[0], tuple(node[1])) for node in nodes
            ),
            tuple(
                (
                    SectorArc(
                        tuple(arc[0]),
                        None if arc[1] is None else tuple(arc[1]),
                        arc[2],
                        arc[3],
                        tuple(arc[4]),
                        tuple(arc[5]),
                        arc[6],
                        tuple(arc[7]),
                        tuple(arc[8]),
                        arc[9],
                    ),
                    guard,
                )
                for arc, guard in arcs
            ),
            tuple((cast(Chart, tuple(chart)), guard) for chart, guard in starts),
            tuple((phase, cast(Chart, tuple(chart))) for phase, chart in graph),
            den,
            tuple(
                tuple((guard, tuple(weights)) for guard, weights in group)
                for group in terms
            ),
            tuple(tuple(group) for group in cover),
            tuple(wrap),
        )
        scale, constant, denominator, geometric, lower, upper, group, origin = clock_raw
        parameters = ClockParameters(
            tuple(scale),
            tuple(constant),
            denominator,
            tuple(geometric),
            lower,
            upper,
            GroupingAction(tuple(group[0]), tuple(group[1]), *group[2:]),
            tuple(origin),
        )
        retain(20 + clock_words(*scale, *constant, denominator, *geometric, *origin))
    source.require_active()
    if source.export_revision() != revision:
        raise PermissionError("prepared CRT index source changed during admission")
    return CRTWeightedClock(source, revision, geometry, *parameters)
