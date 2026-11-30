"""Check the retained symbolic entry writer proof boundary."""

from collections.abc import Mapping

from devtools.checks.isabelle_syntax import Session
from devtools.paths import isabelle_root

ISABELLE = isabelle_root()


def test_symbolic_entry_owner_has_no_c1_ancestry(
    repository_sessions: Mapping[str, Session],
) -> None:
    from devtools.checks.isabelle_syntax import (
        parse_theory_header,
        session_dependency_closure,
    )

    owner = repository_sessions["Comma_Symbolic_Entry_Source"]
    writer = repository_sessions["Comma_Symbolic_First_Sector_Writer"]
    assert owner.parent == "Comma_Chart_Bridge"
    assert owner.theories == ("Comma_Symbolic_Entry_Cut",)
    assert owner.name in writer.dependencies
    reached = session_dependency_closure(
        tuple(repository_sessions.values()), (writer.name,)
    )
    assert "Comma_C1_Occurrence" not in reached
    assert "Comma_Cylinder" not in reached
    path = ISABELLE / owner.directory / "Comma_Symbolic_Entry_Cut.thy"
    _, imports = parse_theory_header(path.read_text(), path)
    assert set(imports) == {
        "Comma_Chart_Bridge.Comma_Chart_Refinement",
        "Comma_Arithmetic.Comma_Literal_Path",
    }
