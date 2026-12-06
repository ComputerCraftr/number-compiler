"""Small admission controls for untrusted structural receipt serialization."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import MagicMock

import pytest

from devtools.experiments.comma.source_first_summary import (
    DecadeSummary,
    SourceFirstSummaryDAG,
)
from devtools.experiments.comma.source_structural_proposal import (
    BoundaryReader,
    OrderedClass,
    StructuralProposal,
)
from devtools.experiments.comma.source_structural_receipts import (
    ordered_class_records,
    structural_proposal_document,
    write_head_components,
)
from number_compiler.sequences.comma.boundary_chart import initial_chart


def test_class_slots_preserve_north_then_zero_and_reject_bad_graphs() -> None:
    classes = (
        OrderedClass(DecadeSummary(2, 3), (1, 0), True),
        OrderedClass(DecadeSummary(0, 0), (), False),
    )
    assert ordered_class_records(classes) == (
        (2, 3, 1, (("N", 1), ("Z", 0))),
        (0, 0, 0, (("none",),)),
    )
    with pytest.raises(ValueError, match="ordered N and Z"):
        ordered_class_records((replace(classes[0], children=(0,)),))
    with pytest.raises(ValueError, match="out of range"):
        ordered_class_records((replace(classes[0], children=(0, 2)),))
    with pytest.raises(ValueError, match="live slots"):
        ordered_class_records((replace(classes[0], children=(0, 0)),))


def test_reader_chart_must_match_its_exact_physical_source() -> None:
    source = MagicMock(spec=SourceFirstSummaryDAG)
    source.source_bindings.return_value = ()
    roots = MagicMock()
    readers = tuple(
        BoundaryReader(kind, digit, initial_chart(kind, digit), roots, roots)
        for kind in ("N", "Z")
        for digit in range(2, 10)
    )
    proposal = StructuralProposal(
        source, readers, (OrderedClass(DecadeSummary(0, 0), (), False),), 1
    )
    with pytest.raises(ValueError, match="raw source chart"):
        structural_proposal_document(proposal)
    with pytest.raises(ValueError, match="ordered sixteen"):
        structural_proposal_document(replace(proposal, readers=readers[:-1]))


def test_head_components_keep_typed_payload_and_refuse_existing_file(
    tmp_path: Path,
) -> None:
    proposal = {
        "source_control": {"nodes": ()},
        "readers": (("N", 3),),
        "nodes": (),
        "classes": (),
    }
    existing = tmp_path / "outcomes.xml"
    existing.write_text("keep", encoding="utf-8")
    with pytest.raises(FileExistsError):
        write_head_components(tmp_path, proposal)
    assert tuple(tmp_path.iterdir()) == (existing,)
    assert existing.read_text(encoding="utf-8") == "keep"

    existing.unlink()
    write_head_components(tmp_path, proposal)
    assert {path.name for path in tmp_path.iterdir()} == {
        "classes.xml",
        "heads.xml",
        "outcomes.xml",
        "source.xml",
    }
    assert (tmp_path / "heads.xml").read_bytes() == (
        b"<array><array><string>N</string><int>3</int></array></array>\n"
    )
