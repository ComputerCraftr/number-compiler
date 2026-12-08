"""Offline independent physical check of an untrusted structural XML proposal.

This is diagnostic evidence, not certificate authority.  It never imports the
compiler or a rank table.  Exact decimal arithmetic skips only complete
single-digit cycles strictly inside one leading-digit sector.
"""

from __future__ import annotations

import argparse
from collections import deque
from math import gcd
from pathlib import Path
from typing import TypeAlias
from xml.etree import ElementTree as ET

from devtools.runs import run_reported

XMLValue: TypeAlias = (
    int | str | list["XMLValue"] | dict[str, "XMLValue"] | tuple[str, "XMLValue"]
)


def decode(root: ET.Element) -> XMLValue:
    """Decode the inert natural/string/array/object interchange format."""
    todo = [(root, False)]
    values: dict[int, XMLValue] = {}
    while todo:
        node, ready = todo.pop()
        if not ready and len(node):
            todo.append((node, True))
            todo.extend((child, False) for child in reversed(node))
            continue
        value: XMLValue
        if node.tag == "int":
            value = int(node.text or "")
            if value < 0:
                raise ValueError("negative proposal natural")
        elif node.tag == "string":
            value = node.text or ""
        elif node.tag == "array":
            value = [values[id(child)] for child in node]
        elif node.tag == "field":
            if len(node) != 1 or set(node.attrib) != {"name"}:
                raise ValueError("malformed proposal field")
            value = (node.attrib["name"], values[id(node[0])])
        elif node.tag == "object":
            fields: dict[str, XMLValue] = {}
            for child in node:
                pair = values[id(child)]
                if (
                    not isinstance(pair, tuple)
                    or len(pair) != 2
                    or type(pair[0]) is not str
                ):
                    raise ValueError("malformed proposal object")
                if pair[0] in fields:
                    raise ValueError("duplicate proposal field")
                fields[pair[0]] = pair[1]
            value = fields
        else:
            raise ValueError("unexpected proposal XML tag")
        values[id(node)] = value
    return values[id(root)]


def array(value: XMLValue) -> list[XMLValue]:
    if not isinstance(value, list):
        raise ValueError("expected proposal array")
    return value


def natural(value: XMLValue) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("expected proposal natural")
    return value


def text(value: XMLValue) -> str:
    if type(value) is not str:
        raise ValueError("expected proposal text")
    return value


def fields(value: XMLValue) -> dict[str, XMLValue]:
    if not isinstance(value, dict):
        raise ValueError("expected proposal object")
    return value


def read_node(nodes: list[XMLValue], root: int, phase: int) -> list[XMLValue]:
    """Read an ordered source node, rejecting overlapping or missing ports."""
    coordinates = tuple(phase % d for d in (4, 3, 7, 11))
    seen: set[int] = set()
    while True:
        if type(root) is not int or root < 0 or root >= len(nodes) or root in seen:
            raise ValueError("invalid or cyclic proposal node")
        seen.add(root)
        node = array(nodes[root])
        if not node:
            raise ValueError("empty proposal node")
        if node[0] != "branch":
            return node
        if len(node) != 3:
            raise ValueError("malformed proposal branch")
        axis = natural(node[1])
        if axis not in range(4):
            raise ValueError("invalid proposal axis")
        matches: list[int] = []
        for item in array(node[2]):
            port = array(item)
            if len(port) != 2:
                raise ValueError("malformed proposal port")
            mask, target = natural(port[0]), natural(port[1])
            if mask & (1 << coordinates[axis]):
                matches.append(target)
        if len(matches) != 1:
            raise ValueError("proposal port is missing or overlaps")
        root = matches[0]


def physical_boundary(
    kind: str, digit: int, phase: int
) -> tuple[int, int, tuple[int, ...], tuple[str, int]]:
    """Independently execute literal integer children to the next stop/fork."""
    exponent = phase if phase >= 5 else phase + 924
    start_exponent = exponent
    value: int = digit * 10**exponent - int(kind == "N")
    first: tuple[str, int] | None = None
    while True:
        scale: int = 10**exponent
        leading = value // scale
        upper = (leading + 1) * scale
        # All numbers at least 100 below the edge have precisely one child,
        # with unchanged leading digit. Sum one complete low-digit cycle.
        if value < upper - 100:
            length = 10 // gcd(leading, 10)
            residue = value % 10
            displacement = 0
            for _ in range(length):
                displacement += 10 * residue + leading
                residue = (residue + leading) % 10
            jumps = (upper - 100 - value) // displacement
            if jumps:
                value += jumps * displacement
                continue
        children: list[int] = []
        for candidate in range(1, 10):
            child = value + 10 * (value % 10) + candidate
            child_scale = scale * 10 if child >= 10 * scale else scale
            if child // child_scale == candidate:
                children.append(child)
        if len(children) != 1:
            if len(children) == 0:
                terminal = 0
            elif len(children) == 2:
                terminal = children[1] // (10**exponent)
                expected = (terminal * 10**exponent - 1, terminal * 10**exponent)
                if tuple(children) != expected:
                    raise ValueError("literal fork lacks ordered boundary children")
            else:
                raise ValueError("literal row has unsupported child width")
            delta = exponent - start_exponent
            if first is None:
                first = ("stop", terminal)
            return delta, terminal, tuple(children), first
        successor = children[0]
        if successor >= 10 * scale:
            if first is None:
                first = ("cross", successor - 10 * scale)
            exponent += 1
        value = successor


def check(path: Path) -> dict[str, int]:
    proposal = fields(decode(ET.parse(path).getroot()))
    if proposal.get("schema") != "comma-crt-boundary-future-proposal-v1":
        raise ValueError("unsupported structural proposal")
    nodes = array(proposal["nodes"])
    raw_rows = array(proposal["readers"])
    raw_classes = array(proposal["classes"])
    control = fields(proposal["source_control"])
    control_nodes = array(control["nodes"])
    if proposal["domains"] != [4, 3, 7, 11] or len(raw_rows) != 16:
        raise ValueError("invalid structural source width")
    rows: list[tuple[str, int, tuple[str, int, int, int], int, int]] = []
    for item in raw_rows:
        row = array(item)
        if len(row) != 5:
            raise ValueError("invalid structural reader width")
        chart_fields = array(row[2])
        if len(chart_fields) != 4:
            raise ValueError("invalid structural chart width")
        rows.append(
            (
                text(row[0]),
                natural(row[1]),
                (
                    text(chart_fields[0]),
                    natural(chart_fields[1]),
                    natural(chart_fields[2]),
                    natural(chart_fields[3]),
                ),
                natural(row[3]),
                natural(row[4]),
            )
        )
    heads = [(kind, a) for kind in ("N", "Z") for a in range(2, 10)]
    if [(row[0], row[1]) for row in rows] != heads:
        raise ValueError("structural source order changed")
    raw: dict[tuple[str, int, int, int], int] = {}
    crossings: dict[int, int] = {}
    for item in array(control["bindings"]):
        binding = array(item)
        if len(binding) < 3:
            raise ValueError("invalid source binding width")
        chart_fields = array(binding[1])
        if len(chart_fields) != 4:
            raise ValueError("invalid source chart width")
        key = (
            text(chart_fields[0]),
            natural(chart_fields[1]),
            natural(chart_fields[2]),
            natural(chart_fields[3]),
        )
        if key in raw:
            raise ValueError("duplicate source chart")
        raw[key] = natural(binding[2])
        if binding[0] == "cross" and key[:3] == ("entry", 1, 1):
            if len(binding) != 4:
                raise ValueError("invalid crossing binding")
            crossings[key[3]] = natural(binding[3])
    reverse: list[list[int]] = [[] for _ in raw_classes]
    edges: list[tuple[int, ...]] = []
    classes: list[tuple[int, int, int]] = []
    for index, item in enumerate(raw_classes):
        row = array(item)
        if len(row) != 4:
            raise ValueError("invalid structural class width")
        height, terminal, live = natural(row[0]), natural(row[1]), natural(row[2])
        slots = array(row[3])
        if terminal not in (0, *range(2, 10)) or live not in (0, 1):
            raise ValueError("invalid structural class output")
        children: tuple[int, ...]
        if terminal == 0:
            if slots != [["none"]]:
                raise ValueError("invalid landmine slots")
            children = ()
        else:
            if len(slots) != 2:
                raise ValueError("invalid ordered fork slots")
            north, zero = array(slots[0]), array(slots[1])
            if len(north) != 2 or len(zero) != 2 or north[0] != "N" or zero[0] != "Z":
                raise ValueError("invalid ordered fork slots")
            children = (natural(north[1]), natural(zero[1]))
        for child in children:
            if child >= len(raw_classes):
                raise ValueError("structural child outside graph")
            reverse[child].append(index)
        edges.append(children)
        classes.append((height, terminal, live))
    remaining = list(map(len, edges))
    queue = deque(index for index, count in enumerate(remaining) if count == 0)
    dead = set(queue)
    while queue:
        child = queue.popleft()
        for parent in reverse[child]:
            remaining[parent] -= 1
            if remaining[parent] == 0:
                dead.add(parent)
                queue.append(parent)
    for index, children in enumerate(edges):
        if classes[index][2] != int(index not in dead) or sum(
            child not in dead for child in children
        ) != int(index not in dead):
            raise ValueError("incorrect live or unique-survivor class")
    for kind, digit, chart, outcome_root, class_root in rows:
        expected_chart = (
            ("near", digit - 1, 0, 1) if kind == "N" else ("entry", digit, 0, 0)
        )
        if chart != expected_chart or chart not in raw:
            raise ValueError("boundary source chart mismatch")
        for phase in range(924):
            height, terminal, _, first = physical_boundary(kind, digit, phase)
            output = read_node(nodes, outcome_root, phase)
            class_leaf = read_node(nodes, class_root, phase)
            source_leaf = read_node(control_nodes, raw[chart], phase)
            if first[0] == "cross":
                if first[1] not in crossings or source_leaf != [
                    "cross",
                    crossings[first[1]],
                ]:
                    raise ValueError(
                        "physical first crossing differs from source binding"
                    )
            elif source_leaf != ["stop", first[1]]:
                raise ValueError("physical first stop differs from source binding")
            if output != ["summary", height, terminal] or class_leaf[0] != "residue":
                raise ValueError("physical outcome differs from reader")
            if len(class_leaf) != 2:
                raise ValueError("class reader has malformed terminal")
            class_id = natural(class_leaf[1])
            if class_id not in range(len(classes)):
                raise ValueError("class reader is outside graph")
            if classes[class_id][:2] != (height, terminal):
                raise ValueError("class output differs from physical result")
            if terminal:
                next_phase = (phase + height) % 924
                north = read_node(nodes, rows[terminal - 2][4], next_phase)
                zero = read_node(nodes, rows[8 + terminal - 2][4], next_phase)
                if (
                    north[0] != "residue"
                    or zero[0] != "residue"
                    or edges[class_id] != (north[1], zero[1])
                ):
                    raise ValueError(
                        "ordered source successor differs from class slots"
                    )
    return {
        "boundary_addresses": len(rows) * 924,
        "classes": len(classes),
        "live": len(classes) - len(dead),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proposal", type=Path)
    args = parser.parse_args()
    print(check(args.proposal))


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
