"""Lazy derived clock geometry bound to the existing source-cycle index."""

from __future__ import annotations

import json
from hashlib import sha256
from struct import Struct
from typing import TYPE_CHECKING, Final, cast
from zlib import decompressobj

from number_compiler.sequences.comma.crt_guard_arena import AXES, RadixNode
from number_compiler.sequences.comma.crt_source_geometry import Chart, PackedSectorArcs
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
PREPARED_SCHEMA: Final[str] = "comma-crt-guard-closure-v4"
_HEADER: Final = Struct("<III")
_NODE: Final = Struct("<12H")
_TERM: Final = Struct("<H6q")
_Weights = tuple[int, int, int, int, int, int]


def _encode_nodes(nodes: tuple[RadixNode | None, ...]) -> bytes:
    if len(nodes) < 2 or nodes[:2] != (None, None):
        raise PermissionError("prepared CRT diagram lost its terminal nodes")
    rows: list[bytes] = []
    for node in nodes[2:]:
        if node is None:
            raise PermissionError("prepared CRT diagram has a missing node")
        axis, children = node
        rows.append(_NODE.pack(axis, *children, *([0] * (11 - len(children)))))
    return b"".join(rows)


def _decode_nodes(raw: memoryview) -> tuple[RadixNode | None, ...]:
    if len(raw) % _NODE.size:
        raise PermissionError("prepared CRT node section has an invalid size")
    return (
        None,
        None,
        *((row[0], row[1 : 1 + AXES[row[0]]]) for row in _NODE.iter_unpack(raw)),
    )


def _decode_terms(
    raw: memoryview, sizes: tuple[int, ...]
) -> tuple[tuple[tuple[int, _Weights], ...], ...]:
    if len(sizes) != AXES[0] or len(raw) != sum(sizes) * _TERM.size:
        raise PermissionError("prepared CRT term section has an invalid size")
    groups = _TERM.iter_unpack(raw)
    return tuple(
        tuple(
            (guard, (a, b, c, d, e, f))
            for guard, a, b, c, d, e, f in (next(groups) for _ in range(size))
        )
        for size in sizes
    )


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
    arcs = PackedSectorArcs.pack(data.iter_arcs())
    nodes = _encode_nodes(data.nodes)
    terms = b"".join(
        _TERM.pack(guard, *weights) for group in data.terms for guard, weights in group
    )
    metadata = json.dumps(
        [
            PREPARED_SCHEMA,
            asset_digest,
            (
                data.starts,
                data.graph,
                data.denominator,
                tuple(map(len, data.terms)),
                data.arc_cover,
                data.wrap,
            ),
            parameters,
        ],
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("ascii")
    return (
        _HEADER.pack(len(metadata), len(nodes), len(terms))
        + metadata
        + nodes
        + terms
        + arcs
    )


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
        handle = path.open("rb")
    except OSError as error:
        raise PermissionError("registered prepared CRT index is missing") from error
    with handle:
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

    with source.clock_scratch() as workspace:
        envelope_nodes = (size + PREPARED_RAW_LIMIT + 7) // 8
        workspace.reserve(nodes=envelope_nodes)
        raw = prepared_payload(wire)
        del wire
        workspace.release(nodes=envelope_nodes - (len(raw) + 7) // 8)
        work(1 + (len(raw) + 65535) // 65536)
        if len(raw) <= _HEADER.size:
            raise PermissionError("prepared CRT index has a foreign section directory")
        metadata_size, node_size, term_size = _HEADER.unpack_from(raw)
        metadata_end = _HEADER.size + metadata_size
        node_end = metadata_end + node_size
        term_end = node_end + term_size
        if not _HEADER.size < metadata_end < node_end < term_end < len(raw):
            raise PermissionError("prepared CRT index has a foreign section directory")
        schema, asset, data_raw, clock_raw = json.loads(
            raw[_HEADER.size : metadata_end]
        )
        if schema != PREPARED_SCHEMA or asset != source.artifact_sha256:
            raise PermissionError("prepared CRT index has a different source binding")
        starts, graph, den, group_sizes, cover, wrap = data_raw
        # Reserve the published guard and action classes before decoding or
        # copying them. The digest above authenticates the finite section schema.
        term_count = sum(group_sizes)
        arc_bytes = len(raw) - term_end
        PackedSectorArcs.rows_for_size(arc_bytes)
        cost = (
            16
            + 2 * (node_size // _NODE.size)
            + 1
            + (arc_bytes + 7) // 8
            + 2 * len(starts)
            + 2 * len(graph)
            + 8 * term_count
            + sum(len(group) for group in cover)
        )
        retain(cost)
        work(2 + node_size // _NODE.size + term_count)
        view = memoryview(raw)
        nodes = _decode_nodes(view[metadata_end:node_end])
        terms = _decode_terms(view[node_end:term_end], tuple(group_sizes))
        # The constructor briefly overlaps the input slice and packed result.
        with source.clock_workspace(nodes=(arc_bytes + 7) // 8):
            arcs = PackedSectorArcs(raw[term_end:])
        geometry = GuardedCycle(
            nodes,
            arcs,
            tuple((cast(Chart, tuple(chart)), guard) for chart, guard in starts),
            tuple((phase, cast(Chart, tuple(chart))) for phase, chart in graph),
            den,
            terms,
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
