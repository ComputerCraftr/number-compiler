"""Decode the rank-free graph section of a proposed v4 Future artifact.

This bounded candidate parser checks graph structure only.  Source-to-row and
writer correctness still require a native theorem and exact artifact admission.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Final

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
)
from number_compiler.sequences.comma.boundary_quotient import BoundaryState
from number_compiler.sequences.comma.future_authority import (
    FutureClassRow,
    FutureControl,
)
from number_compiler.sequences.comma.future_provider_codec import (
    FUTURE_SOURCE_UNIVERSE,
    SOURCE_COUNT,
    charge_work_amount,
    decode_source_mdd,
    future_candidate_sha256,
    preflight_future_candidate,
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
        class_id = self.source_classes.lookup(source, charge_work=charge_work)
        slot, child = self.selected_live_child(class_id, charge_work=charge_work)
        return class_id, slot, child


def _decode_rows(
    controls: list[object], children: list[object], live: list[object]
) -> tuple[LiveGraphRow, ...]:
    size = len(controls)
    rows: list[LiveGraphRow] = []
    for raw_control, raw_row, raw_live in zip(controls, children, live, strict=True):
        if not is_object_list_instance(raw_control) or len(raw_control) != 2:
            raise ValueError("future class control is malformed")
        kind, coefficient = raw_control
        if kind == "fork" and type(kind) is str:
            if type(coefficient) is not int or not 2 <= coefficient <= 9:
                raise ValueError("future Fork needs an exact coefficient")
            control = FutureControl("fork", coefficient)
        elif kind == "landmine" and type(kind) is str and coefficient is None:
            control = FutureControl("landmine", None)
        else:
            raise ValueError("future class control is neither Fork nor Landmine")
        if not is_object_list_instance(raw_row) or len(raw_row) != 2:
            raise ValueError("future class row must have two ordered slots")
        targets: list[int | None] = []
        for target in raw_row:
            if target is None:
                targets.append(None)
            elif type(target) is int and 0 <= target < size:
                targets.append(target)
            else:
                raise ValueError("future ordered child leaves the class table")
        if control.kind == "landmine" and targets != [None, None]:
            raise ValueError("future Landmine row carries child edges")
        if control.kind == "fork" and any(target is None for target in targets):
            raise ValueError("future Fork row lost an ordered child")
        if type(raw_live) is not bool:
            raise ValueError("future live classification must contain exact booleans")
        rows.append(LiveGraphRow(control, (targets[0], targets[1]), raw_live))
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


def parse_live_graph_candidate(
    record: Mapping[str, object], *, charge_work: Callable[[int], None]
) -> ParsedLiveGraph:
    """Snapshot and structurally validate an untrusted rank-free graph section."""
    snapshot = preflight_future_candidate(record, charge_work=charge_work)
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
    return ParsedLiveGraph(source, rows, future_candidate_sha256(snapshot))
