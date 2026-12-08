"""Emit untrusted source-bound Comma CRT actions as canonical decision DAGs.

Node indices are serialization references.  Control rows carry the complete
physical source chart and its ordered local successor bindings.  Summary roots
are separate and still require a checked source/recurrence proof.
"""

from __future__ import annotations

import argparse
import json
import xml.etree.ElementTree as ET
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path
from typing import TextIO

from devtools.experiments.comma.decision_operations import ArenaRoot
from devtools.experiments.comma.source_first_summary import (
    CrossBinding,
    CrossControl,
    DecadeSummary,
    EntryBinding,
    NearBinding,
    SourceFirstSummaryDAG,
    StopControl,
    build_source_first_summary_dag,
)
from devtools.runs import run_reported
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_dictionary,
    is_object_list_instance,
    is_object_tuple,
)
from number_compiler.arithmetic.functions.decision import MultiTerminalDecisionArena
from number_compiler.sequences.comma.boundary_chart import BoundaryChart
from number_compiler.sequences.comma.domain import canonical_offset_orbit

DOMAINS = (4, 3, 7, 11)
CONTROL_SCHEMA = "comma-crt-source-control-dag-v1"
SUMMARY_SCHEMA = "comma-crt-summary-recurrence-dag-v1"


@dataclass(frozen=True, slots=True)
class DecisionDAG:
    """A child-before-parent DAG with source-independent local indices."""

    nodes: tuple[tuple[object, ...], ...]
    index: dict[int, int]


def _terminal(value: object) -> tuple[object, ...]:
    if type(value) is int and value >= 0:
        return ("residue", value)
    if type(value) is StopControl:
        return ("stop", value.terminal)
    if type(value) is CrossControl:
        return ("cross", value.offset)
    if type(value) is DecadeSummary:
        return ("summary", value.height, value.terminal)
    raise ValueError("unresolved or unrecognized source DAG leaf")


def decision_dag(
    arena: MultiTerminalDecisionArena, roots: tuple[ArenaRoot, ...]
) -> DecisionDAG:
    if arena.domains != DOMAINS or arena.order != (0, 1, 2, 3):
        raise ValueError("source DAG uses an unexpected clock or variable order")
    if any(type(root) is not ArenaRoot or root.arena is not arena for root in roots):
        raise ValueError("source DAG roots require their issuing arena")
    emitted: list[tuple[object, ...]] = []
    indices: dict[int, int] = {}
    pending = [(root.node, False) for root in reversed(roots)]
    while pending:
        node, ready = pending.pop()
        if node in indices:
            continue
        record = arena.decision_record(node)
        if record[0] == "T":
            item = _terminal(record[1])
        else:
            level, edges = record[1], tuple(sorted(record[2], key=lambda row: row[1]))
            if not ready:
                pending.append((node, True))
                pending.extend((child, False) for child, _ in reversed(edges))
                continue
            output_edges: list[tuple[int, int]] = []
            for child, mask in edges:
                next_record = arena.decision_record(child)
                if next_record[0] == "N" and next_record[1] <= level:
                    raise ValueError("source DAG violates its ordered axes")
                output_edges.append((mask, indices[child]))
            item = ("branch", level, tuple(output_edges))
        indices[node] = len(emitted)
        emitted.append(item)
    return DecisionDAG(tuple(emitted), indices)


def chart_record(chart: BoundaryChart) -> tuple[str, int, int, int]:
    return (chart.kind, chart.leading, chart.delta, chart.coordinate)


def _roots(
    dag: SourceFirstSummaryDAG,
) -> tuple[tuple[int, ArenaRoot, ArenaRoot], ...]:
    rows = tuple(sorted(dag.roots(), key=lambda row: canonical_offset_orbit(row[0])))
    if tuple(canonical_offset_orbit(row[0]) for row in rows) != tuple(range(46)):
        raise ValueError("source DAG roots do not cover the canonical offset orbits")
    return rows


def source_control_document(dag: SourceFirstSummaryDAG) -> dict[str, object]:
    """Emit source charts, their local output equations and control DAG."""
    roots = _roots(dag)
    bindings = dag.source_bindings()
    demanded = [row[1] for row in roots]
    demanded.extend(binding.control for binding in bindings)
    demanded.extend(
        binding.selector for binding in bindings if type(binding) is EntryBinding
    )
    arena = roots[0][1].arena
    graph = decision_dag(arena, tuple(demanded))
    records: list[object] = []
    for binding in bindings:
        source = chart_record(binding.source)
        output = graph.index[binding.control.node]
        if type(binding) is EntryBinding:
            records.append(
                (
                    "entry",
                    source,
                    output,
                    binding.displacement,
                    graph.index[binding.selector.node],
                    tuple(
                        (power, chart_record(target)) for power, target in binding.cases
                    ),
                )
            )
        elif type(binding) is NearBinding:
            target = binding.target
            if target.next_chart is None:
                successor: tuple[object, ...] = ("stop", target.fork_a or 0)
            else:
                successor = ("next", chart_record(target.next_chart))
            records.append(
                ("near", source, output, target.literal_increment, successor)
            )
        elif type(binding) is CrossBinding:
            records.append(("cross", source, output, binding.receiving_offset))
        else:
            raise ValueError("unknown source chart binding")
    return {
        "schema": CONTROL_SCHEMA,
        "domains": DOMAINS,
        "nodes": graph.nodes,
        "roots": tuple(
            (offset, graph.index[control.node]) for offset, control, _ in roots
        ),
        "bindings": tuple(records),
    }


def summary_recurrence_document(dag: SourceFirstSummaryDAG) -> dict[str, object]:
    """Emit output-bearing summary roots for later recurrence certification."""
    roots = _roots(dag)
    arena = roots[0][2].arena
    graph = decision_dag(arena, tuple(summary for _, _, summary in roots))
    return {
        "schema": SUMMARY_SCHEMA,
        "domains": DOMAINS,
        "nodes": graph.nodes,
        "roots": tuple(
            (offset, graph.index[summary.node]) for offset, _, summary in roots
        ),
    }


def xml_document(document: object) -> str:
    """Encode ordered typed data as inert XML for Isabelle's XML parser."""
    root = ET.Element("object")
    pending: list[tuple[ET.Element, object]] = [(root, document)]
    while pending:
        element, value = pending.pop()
        if is_object_dictionary(value) and type(value) is dict:
            element.tag = "object"
            fields: list[tuple[str, object]] = []
            for key, item in value.items():
                if type(key) is not str:
                    raise TypeError("XML object keys must be strings")
                fields.append((key, item))
            for key, item in sorted(fields, key=lambda field: field[0]):
                field = ET.SubElement(element, "field", {"name": key})
                child = ET.SubElement(field, "pending")
                pending.append((child, item))
        elif is_object_list_instance(value) or is_object_tuple(value):
            element.tag = "array"
            for item in value:
                child = ET.SubElement(element, "pending")
                pending.append((child, item))
        elif type(value) is int and value >= 0:
            element.tag = "int"
            element.text = str(value)
        elif type(value) is str:
            element.tag = "string"
            element.text = value
        else:
            raise TypeError("XML data must contain arrays, objects, naturals or tags")
    return ET.tostring(root, encoding="unicode", short_empty_elements=True)


def write_receipts(
    receipts: tuple[tuple[Path, object], ...],
    *,
    encoding_format: str,
) -> None:
    """Reserve all receipt paths before writing and roll back failed writes."""
    if encoding_format not in ("json", "xml"):
        raise ValueError("receipt format must be json or xml")
    created: list[tuple[Path, int, int]] = []
    try:
        with ExitStack() as stack:
            streams: list[TextIO] = []
            for path, _ in receipts:
                opened = stack.enter_context(path.open("x", encoding="utf-8"))
                identity = path.stat()
                created.append((path, identity.st_dev, identity.st_ino))
                streams.append(opened)
            for stream, (_, document) in zip(streams, receipts, strict=True):
                if encoding_format == "json":
                    json.dump(document, stream, separators=(",", ":"), sort_keys=True)
                else:
                    stream.write(xml_document(document))
                stream.write("\n")
    except BaseException:
        for path, device, inode in created:
            try:
                identity = path.stat()
                if (identity.st_dev, identity.st_ino) == (device, inode):
                    path.unlink()
            except FileNotFoundError:
                pass
        raise


def write_documents(
    control: Path,
    summary: Path,
    control_document: dict[str, object],
    summary_document: dict[str, object],
    *,
    encoding_format: str = "json",
) -> None:
    """Write the control and summary together under their requested format."""
    write_receipts(
        ((control, control_document), (summary, summary_document)),
        encoding_format=encoding_format,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control", type=Path, help="new untrusted control JSON")
    parser.add_argument("summary", type=Path, help="new untrusted recurrence receipt")
    parser.add_argument("--format", choices=("json", "xml"), default="json")
    args = parser.parse_args()
    dag = build_source_first_summary_dag()
    write_documents(
        args.control,
        args.summary,
        source_control_document(dag),
        summary_recurrence_document(dag),
        encoding_format=args.format,
    )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
