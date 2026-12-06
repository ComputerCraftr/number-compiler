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
