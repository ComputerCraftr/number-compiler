"""Bounded controls for the independent structural proposal verifier."""

from xml.etree import ElementTree as ET

import pytest

from devtools.verification.comma_structural_literal_check import (
    XMLValue,
    decode,
    physical_boundary,
    read_node,
)


def test_literal_boundary_reference_and_first_crossing() -> None:
    height, terminal, children, first = physical_boundary("N", 2, 10)
    assert (height, terminal, first) == (2, 7, ("cross", 19))
    assert children == (7 * 10**12 - 1, 7 * 10**12)
    height, terminal, children, first = physical_boundary("N", 3, 100)
    assert (height, terminal, children, first) == (
        0,
        5,
        (5 * 10**100 - 1, 5 * 10**100),
        ("stop", 5),
    )


def test_parser_and_decision_reader_reject_malformed_controls() -> None:
    with pytest.raises(ValueError, match="duplicate proposal field"):
        decode(
            ET.fromstring(
                '<object><field name="x"><int>1</int></field><field name="x"><int>2</int></field></object>'
            )
        )
    nodes: list[XMLValue] = [
        ["residue", 3],
        ["residue", 4],
        ["branch", 0, [[3, 0], [6, 1]]],
    ]
    with pytest.raises(ValueError, match="missing or overlaps"):
        read_node(nodes, 2, 1)
    with pytest.raises(ValueError, match="missing or overlaps"):
        read_node(nodes, 2, 3)
