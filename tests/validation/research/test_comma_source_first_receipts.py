"""Small structural controls for the untrusted source-first CRT emitter."""

from pathlib import Path
from xml.etree import ElementTree

import pytest

from devtools.experiments.comma.decision_operations import arena_root, decision_apply
from devtools.experiments.comma.source_first_dag_receipts import (
    write_documents,
    xml_document,
)
from number_compiler.arithmetic.functions.decision import MultiTerminalDecisionArena


def test_xml_fields_are_ordered_and_typed() -> None:
    root = ElementTree.fromstring(xml_document({"z": [2, "stop"], "a": 0}))
    assert root.tag == "object"
    assert [field.attrib["name"] for field in root] == ["a", "z"]
    assert root[0][0].tag == "int" and root[0][0].text == "0"
    assert [child.tag for child in root[1][0]] == ["int", "string"]
    with pytest.raises(TypeError):
        xml_document({"bad": -1})


def test_emitter_refuses_existing_output_without_partial_publication(
    tmp_path: Path,
) -> None:
    control = tmp_path / "control.xml"
    summary = tmp_path / "summary.xml"
    summary.write_text("existing")
    with pytest.raises(FileExistsError):
        write_documents(
            control, summary, {"schema": "x"}, {"schema": "y"}, encoding_format="xml"
        )
    assert not control.exists()
    assert summary.read_text() == "existing"


def test_decision_root_rejects_foreign_arena() -> None:
    owner = MultiTerminalDecisionArena((2,))
    foreign = MultiTerminalDecisionArena((2,))
    root = arena_root(owner, owner.terminal(0))
    with pytest.raises(ValueError, match="different arena"):
        decision_apply(foreign, (root,), lambda values: values[0])


def test_compaction_keeps_shared_roots_and_charges_both_arenas() -> None:
    from devtools.experiments.comma.decision_operations import compact_decision_roots

    arena = MultiTerminalDecisionArena((2, 2))
    zero, one = arena.terminal(0), arena.terminal(1)
    tail = arena.intern_partition(1, {zero: 1, one: 2})
    root = arena.intern_partition(0, {tail: 1, zero: 2})
    for value in range(8):
        arena.terminal(("unreachable", value))
    requested = (
        arena_root(arena, root),
        arena_root(arena, tail),
        arena_root(arena, root),
    )
    moved = compact_decision_roots(requested, node_limit=arena.node_count + 10)
    assert moved[0].arena is moved[1].arena and moved[0].node == moved[2].node
    assert moved[0].arena.node_count < arena.node_count
    for first in range(2):
        for second in range(2):
            for old, new in zip(requested, moved, strict=True):
                assert old.arena.evaluate(
                    old.node, (first, second)
                ) == new.arena.evaluate(new.node, (first, second))
    with pytest.raises(ValueError, match="simultaneous node limit"):
        compact_decision_roots(requested, node_limit=arena.node_count)
    foreign = MultiTerminalDecisionArena((2, 2))
    with pytest.raises(ValueError, match="one source arena"):
        compact_decision_roots(
            (requested[0], arena_root(foreign, foreign.terminal(0))), node_limit=100
        )
