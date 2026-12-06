"""Check proof ownership at the Comma branch and period boundary."""

import pytest

from devtools.checks import isabelle_proof_index as index
from tests.support.isabelle_proof_graph import RepositoryProofGraph, session_ancestors


@pytest.mark.parametrize(
    ("target", "required"),
    [
        ("Comma_Branch_Induction", {"Comma_Future_Check"}),
        ("Comma_Return_Induction", {"Comma_Future_Literal"}),
        (
            "Comma_Branch_Instance",
            {"Comma_Semantic_Branch_Z2"},
        ),
        ("Comma_Branch_Period", {"Comma_Branch_Induction", "Comma_Return_Induction"}),
        ("Comma_Selected_Return_Blocks", {"Comma_Branch_Period"}),
        (
            "Comma_Branch_Period_Instance",
            {
                "Comma_Branch_Period",
                "Comma_Return_Instance",
                "Comma_Branch_Period_Engine",
            },
        ),
    ],
)
@pytest.mark.validation
def test_local_induction_does_not_require_global_rank_or_summary_instances(
    target: str,
    required: set[str],
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    ancestors = session_ancestors(sessions, target)
    assert required <= ancestors
    if target == "Comma_Return_Induction":
        assert "Comma_Future_Check" not in ancestors
    assert ancestors.isdisjoint(
        {
            "Comma_Future_Rank_Data",
            "Comma_Decade_Summary_Checked",
            "Comma_Future_Structural_Instance",
            "Comma_Future_Checked_Instance",
            "Comma_Forest_Legacy",
        }
    )


@pytest.mark.validation
def test_period_inherits_checked_return_instead_of_replaying_imported_setup(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    # A `sessions` dependency grants theory access but reloads its ML setup;
    # only the parent heap preserves the concrete producer's checked catalog.
    assert sessions["Comma_Branch_Period_Instance"].parent == "Comma_Return_Instance"
    assert sessions["Comma_Return_Instance"].parent == "Comma_Return_Engine"
    return_path = (
        index.ISABELLE
        / "families/comma/audit/comma_return_instance/Comma_Return_Instance.thy"
    )
    _, imports = repository_proof_graph.headers[return_path]
    assert "Comma_Return_Engine.Comma_Return_Engine" in imports
    branch = session_ancestors(sessions, "Comma_Branch_Instance")
    assert "Comma_Semantic_Branch_Z2" in branch
    assert branch.isdisjoint(
        {"Comma_Return_Engine", "Comma_Return_Induction", "Comma_Branch_Induction"}
    )


@pytest.mark.validation
def test_checked_rank_issues_semantic_boundary_without_fuel_sessions(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    for target in ("Comma_Semantic_Rank_Bridge", "Comma_Fast_Totality"):
        ancestors = session_ancestors(sessions, target)
        assert "Comma_Semantic_Total_Macro" in ancestors
        assert ancestors.isdisjoint({"Comma_Total_Macro", "Comma_Cylinder"})


@pytest.mark.validation
def test_z7_source_termination_excludes_legacy_fuel_sessions(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    ancestors = session_ancestors(
        repository_proof_graph.sessions, "Comma_Semantic_Z7_5"
    )
    assert "Comma_Semantic_Branch_Induction" in ancestors
    assert ancestors.isdisjoint(
        {"Comma_Cylinder", "Comma_Total_Macro", "Comma_Quotient_Totality"}
    )
