"""Serialize untrusted structural proposals as inert ordered certificate data."""

from __future__ import annotations

import argparse
from collections.abc import Mapping
from pathlib import Path

from devtools.experiments.comma.decision_operations import ArenaRoot
from devtools.experiments.comma.source_first_dag_receipts import (
    DOMAINS,
    chart_record,
    decision_dag,
    source_control_document,
    write_receipts,
    xml_document,
)
from devtools.experiments.comma.source_first_summary import DecadeSummary
from devtools.experiments.comma.source_structural_proposal import (
    OrderedClass,
    StructuralProposal,
    build_source_structural_proposal,
)
from devtools.runs import run_reported
from number_compiler.sequences.comma.boundary_chart import initial_chart

STRUCTURAL_SCHEMA = "comma-crt-boundary-future-proposal-v1"


def ordered_class_records(
    classes: tuple[OrderedClass, ...],
) -> tuple[tuple[object, ...], ...]:
    """Validate explicit terminal/N/Z slots and their closed live relation."""
    if type(classes) is not tuple or not classes:
        raise ValueError("structural class records must be a nonempty tuple")
    result: list[tuple[object, ...]] = []
    for item in classes:
        if type(item) is not OrderedClass or type(item.output) is not DecadeSummary:
            raise ValueError("malformed structural class output")
        if type(item.children) is not tuple or type(item.live) is not bool:
            raise ValueError("malformed structural class slots")
        if any(
            type(child) is not int or not 0 <= child < len(classes)
            for child in item.children
        ):
            raise ValueError("structural class child is out of range")
        if item.output.terminal == 0:
            if item.children or item.live:
                raise ValueError(
                    "landmine class must have no ordered slots and be dead"
                )
            slots: tuple[tuple[object, ...], ...] = (("none",),)
        else:
            if len(item.children) != 2:
                raise ValueError("fork class must have ordered N and Z slots")
            slots = (("N", item.children[0]), ("Z", item.children[1]))
        result.append((item.output.height, item.output.terminal, int(item.live), slots))
    for item in classes:
        surviving = sum(classes[child].live for child in item.children)
        if surviving != int(item.live):
            raise ValueError("structural class does not have its required live slots")
    return tuple(result)


def structural_proposal_document(proposal: StructuralProposal) -> dict[str, object]:
    """Bind each physical initial chart to its untrusted outcome and class roots."""
    if (
        type(proposal) is not StructuralProposal
        or type(proposal.refinements) is not int
        or proposal.refinements <= 0
    ):
        raise ValueError("malformed structural proposal")
    heads = tuple((kind, digit) for kind in ("N", "Z") for digit in range(2, 10))
    if (
        type(proposal.readers) is not tuple
        or tuple((row.kind, row.digit) for row in proposal.readers) != heads
    ):
        raise ValueError("structural proposal must bind the ordered sixteen sources")
    bindings = {
        binding.source: binding for binding in proposal.source.source_bindings()
    }
    roots: list[ArenaRoot] = []
    for row in proposal.readers:
        if (
            row.source != initial_chart(row.kind, row.digit)
            or row.source not in bindings
        ):
            raise ValueError("structural reader differs from its raw source chart")
        if (
            row.outcome.arena is not row.future_class.arena
            or row.outcome.arena is not bindings[row.source].control.arena
        ):
            raise ValueError("structural reader belongs to a different source arena")
        roots.extend((row.outcome, row.future_class))

    def validate_leaves(root: ArenaRoot, *, class_read: bool) -> None:
        seen: set[int] = set()
        pending = [root.node]
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            record = root.arena.decision_record(node)
            if record[0] == "N":
                pending.extend(child for child, _ in record[2])
            elif class_read:
                value = record[1]
                if type(value) is not int or not 0 <= value < len(proposal.classes):
                    raise ValueError("structural class reader has an invalid terminal")
            elif type(record[1]) is not DecadeSummary:
                raise ValueError("structural outcome reader has an invalid terminal")

    for row in proposal.readers:
        validate_leaves(row.outcome, class_read=False)
        validate_leaves(row.future_class, class_read=True)
    graph = decision_dag(roots[0].arena, tuple(roots))
    return {
        "schema": STRUCTURAL_SCHEMA,
        "domains": DOMAINS,
        "source_control": source_control_document(proposal.source),
        "nodes": graph.nodes,
        "readers": tuple(
            (
                row.kind,
                row.digit,
                chart_record(row.source),
                graph.index[row.outcome.node],
                graph.index[row.future_class.node],
            )
            for row in proposal.readers
        ),
        "classes": ordered_class_records(proposal.classes),
    }


def structural_proposal_xml(proposal: StructuralProposal) -> str:
    """Emit an inert XML candidate; consumers must independently certify it."""
    return xml_document(structural_proposal_document(proposal))


def write_head_components(directory: Path, document: Mapping[str, object]) -> None:
    """Emit the input components consumed by the scoped source-head check."""
    components = (
        ("source.xml", "source_control"),
        ("heads.xml", "readers"),
        ("outcomes.xml", "nodes"),
        ("classes.xml", "classes"),
    )
    write_receipts(
        tuple((directory / name, document[key]) for name, key in components),
        encoding_format="xml",
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="existing destination for new XML files"
    )
    args = parser.parse_args()
    proposal = build_source_structural_proposal()
    write_head_components(args.directory, structural_proposal_document(proposal))


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
