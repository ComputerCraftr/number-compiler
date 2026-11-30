"""Decode the rank-free graph section of a proposed v4 Future artifact.

This bounded candidate parser checks graph structure only.  Source-to-row and
writer correctness still require a native theorem and exact artifact admission.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from hashlib import sha256
from typing import Final

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
)
from number_compiler.resources.bounded_json import NodeReserver
from number_compiler.sequences.comma.artifact_json import (
    MAX_CANDIDATE_BYTES,
    canonical_json_bytes,
    decode_future_candidate_json,
    preflight_future_candidate,
)
from number_compiler.sequences.comma.boundary_quotient import (
    BoundaryState,
    boundary_state_signature,
)
from number_compiler.sequences.comma.future_authority import (
    FutureClassRow,
    FutureControl,
)
from number_compiler.sequences.comma.future_codec_common import (
    FUTURE_SOURCE_UNIVERSE,
    SOURCE_COUNT,
    charge_work_amount,
    decode_control_and_children,
    decode_source_mdd,
)
from number_compiler.sequences.comma.future_source_mdd import FutureSourceMDD

LIVE_GRAPH_FORMAT: Final = "comma-semantic-future-graph-v4"
LIVE_GRAPH_AUTHORITY: Final = "untrusted-source-derived-candidate"
_GRAPH_FIELDS: Final = frozenset(
    {
        "format",
        "authority",
        "state_universe",
        "source_radices",
        "source_roots",
        "source_nodes",
        "controls",
        "ordered_children",
        "live_classes",
    }
)


@dataclass(frozen=True, slots=True)
class LiveGraphRow:
    """A candidate terminal and its two ordered class slots."""

    control: FutureControl
    ordered_children: FutureClassRow
    live: bool


@dataclass(frozen=True, slots=True)
class ParsedLiveGraph:
    """Bounded graph data with no native release authority."""

    source_classes: FutureSourceMDD
    rows: tuple[LiveGraphRow, ...]
    artifact_sha256: str

    def selected_live_child(
        self, class_id: int, *, charge_work: Callable[[int], None]
    ) -> tuple[int, int]:
        """Return the unique live slot and target of a structurally valid row."""
        if type(class_id) is not int or not 0 <= class_id < len(self.rows):
            raise ValueError("future class identifier is out of range")
        charge_work_amount(charge_work, 1)
        row = self.rows[class_id]
        if not row.live or row.control.kind != "fork":
            raise ValueError("future class has no live ordered child")
        slots = tuple(
            (slot, target)
            for slot, target in enumerate(row.ordered_children)
            if target is not None and self.rows[target].live
        )
        if len(slots) != 1:
            raise ValueError("future class does not have one live ordered slot")
        return slots[0]

    def select_source(
        self, source: BoundaryState, *, charge_work: Callable[[int], None]
    ) -> tuple[int, int, int]:
        """Resolve a source class and its selected slot without issuing authority."""
        source_signature = boundary_state_signature(source)
        class_id = self.source_classes.lookup(source, charge_work=charge_work)
        slot, child = self.selected_live_child(class_id, charge_work=charge_work)
        if boundary_state_signature(source) != source_signature:
            raise PermissionError("source changed during future graph selection")
        return class_id, slot, child

    def select_ordered_source_child(
        self,
        source: BoundaryState,
        children: tuple[BoundaryState, BoundaryState],
        *,
        charge_work: Callable[[int], None],
    ) -> tuple[int, BoundaryState]:
        """Match supplied slots to candidate classes without issuing authority."""
        if (
            type(children) is not tuple
            or len(children) != 2
            or any(type(child) is not BoundaryState for child in children)
        ):
            raise TypeError("future source requires two ordered boundary children")
        source_signature = boundary_state_signature(source)
        child_signatures = tuple(boundary_state_signature(child) for child in children)
        if tuple(signature[0] for signature in child_signatures) != ("N", "Z"):
            raise ValueError("physical children must retain ordered N/Z slots")
        class_id, selected_slot, _ = self.select_source(source, charge_work=charge_work)
        row = self.rows[class_id]
        if any(
            signature[1] != row.control.fork_coefficient
            for signature in child_signatures
        ):
            raise ValueError("physical child coefficient differs from the Fork control")
        if child_signatures[0][2] != child_signatures[1][2]:
            raise ValueError("physical children have different exponent residues")
        expected = row.ordered_children
        for slot, child in enumerate(children):
            actual = self.source_classes.lookup(child, charge_work=charge_work)
            if actual != expected[slot]:
                raise ValueError("physical child does not match its ordered class slot")
        if (
            boundary_state_signature(source) != source_signature
            or tuple(boundary_state_signature(child) for child in children)
            != child_signatures
        ):
            raise PermissionError("source or ordered children changed during selection")
        return selected_slot, children[selected_slot]


def _decode_rows(
    controls: list[object], children: list[object], live: list[object]
) -> tuple[LiveGraphRow, ...]:
    size = len(controls)
    rows: list[LiveGraphRow] = []
    for raw_control, raw_row, raw_live in zip(controls, children, live, strict=True):
        control, targets = decode_control_and_children(
            raw_control, raw_row, class_count=size
        )
        if type(raw_live) is not bool:
            raise ValueError("future live classification must contain exact booleans")
        rows.append(LiveGraphRow(control, targets, raw_live))
    return tuple(rows)


def _validate_liveness(rows: tuple[LiveGraphRow, ...]) -> None:
    """Check unique live slots and acyclicity of the dead induced graph."""
    reverse: list[list[int]] = [[] for _ in rows]
    remaining = [0] * len(rows)
    dead_count = 0
    for source, row in enumerate(rows):
        live_slots = 0
        if not row.live:
            dead_count += 1
        for target in row.ordered_children:
            if target is None:
                continue
            if rows[target].live:
                live_slots += 1
                if not row.live:
                    raise ValueError("dead future class has a live child")
            elif not row.live:
                remaining[source] += 1
                reverse[target].append(source)
        if row.live and live_slots != 1:
            raise ValueError("live future class must have one live ordered slot")

    pending = deque(
        index
        for index, row in enumerate(rows)
        if not row.live and remaining[index] == 0
    )
    removed = 0
    while pending:
        target = pending.popleft()
        removed += 1
        for source in reverse[target]:
            remaining[source] -= 1
            if remaining[source] == 0:
                pending.append(source)
    if removed != dead_count:
        raise ValueError("dead future subgraph contains a cycle")


def parse_live_graph_candidate_with_bytes(
    record: Mapping[str, object],
    *,
    charge_work: Callable[[int], None],
    reserve_nodes: NodeReserver | None = None,
) -> tuple[ParsedLiveGraph, bytes]:
    """Validate an untrusted graph and return its canonical snapshot bytes."""
    snapshot = preflight_future_candidate(
        record, charge_work=charge_work, reserve_nodes=reserve_nodes
    )
    if frozenset(snapshot) != _GRAPH_FIELDS:
        raise ValueError("future graph fields differ from the supported schema")
    if snapshot.get("format") != LIVE_GRAPH_FORMAT:
        raise ValueError("unsupported future graph version")
    if snapshot.get("authority") != LIVE_GRAPH_AUTHORITY:
        raise ValueError("future graph authority marker is unsupported")
    if snapshot.get("state_universe") != FUTURE_SOURCE_UNIVERSE:
        raise ValueError("future graph source universe differs from the contract")
    controls = snapshot.get("controls")
    children = snapshot.get("ordered_children")
    live = snapshot.get("live_classes")
    if not (
        is_object_list_instance(controls)
        and is_object_list_instance(children)
        and is_object_list_instance(live)
    ):
        raise TypeError(
            "future graph controls, children, and live flags must be arrays"
        )
    size = len(controls)
    if not 0 < size <= SOURCE_COUNT:
        raise ValueError("future graph class table has an invalid bounded size")
    if len(children) != size or len(live) != size:
        raise ValueError("future graph class columns differ in size")
    source = decode_source_mdd(snapshot, class_count=size, charge_work=charge_work)
    charge_work_amount(charge_work, 6 * size)
    rows = _decode_rows(controls, children, live)
    _validate_liveness(rows)
    payload = canonical_json_bytes(snapshot)
    return ParsedLiveGraph(source, rows, sha256(payload).hexdigest()), payload


def parse_live_graph_candidate(
    record: Mapping[str, object], *, charge_work: Callable[[int], None]
) -> ParsedLiveGraph:
    """Snapshot and structurally validate an untrusted rank-free graph section."""
    graph, _payload = parse_live_graph_candidate_with_bytes(
        record, charge_work=charge_work
    )
    return graph


def parse_live_graph_payload(
    payload: bytes,
    *,
    charge_work: Callable[[int], None],
    reserve_nodes: NodeReserver | None = None,
) -> ParsedLiveGraph:
    """Read the exact native graph bytes as an untrusted candidate."""
    if type(payload) is not bytes:
        raise TypeError("future candidate must use immutable bytes")
    if len(payload) > MAX_CANDIDATE_BYTES:
        raise ValueError("future candidate exceeds the bounded input size")
    charge_work_amount(charge_work, max(1, (len(payload) + 65_535) // 65_536))
    record = decode_future_candidate_json(payload)
    graph, canonical = parse_live_graph_candidate_with_bytes(
        record, charge_work=charge_work, reserve_nodes=reserve_nodes
    )
    if canonical != payload:
        raise ValueError("future candidate JSON is not in canonical form")
    return graph
