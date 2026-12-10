"""Check proof ownership at the Comma branch and period boundary."""

import pytest

from devtools.checks import isabelle_proof_index as index
from tests.support.isabelle_proof_graph import RepositoryProofGraph, session_ancestors


@pytest.mark.parametrize(
    ("target", "required"),
    [
        ("Comma_Semantic_Branch_Induction", {"Comma_Semantic_Literal_Bridge"}),
        (
            "Comma_Branch_Instance",
            {"Comma_Semantic_Branch_Z2"},
        ),
        (
            "Comma_Branch_Period",
            {"Comma_Semantic_Branch_Induction", "Comma_Return_Path"},
        ),
        ("Comma_Selected_Return_Blocks", {"Comma_Branch_Period"}),
        (
            "Comma_Branch_Period_Instance",
            {
                "Comma_Return_Instance",
                "Comma_Source_Cycle_Sibling",
                "Comma_Source_Cycle_Return_Replacement",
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
    assert ancestors.isdisjoint(
        {"Comma_Cylinder", "Comma_Total_Macro", "Comma_Future_Check"}
    )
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
def test_entry_arithmetic_uses_fuel_free_sector(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    ancestors = session_ancestors(sessions, "Comma_Frobenius_Entry")
    assert "Comma_Fast_Sector" in ancestors
    assert "Comma_Fast_Control" not in ancestors
    imports = repository_proof_graph.theory_imports["Comma_Frobenius_Entry"]
    assert "Comma_Fast_Sector.Comma_Sector_Alphabet" in imports
    assert "Comma_Fast_Control" not in sessions


@pytest.mark.validation
def test_decade_helix_uses_direct_physical_control(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    ancestors = session_ancestors(sessions, "Comma_Decade_Helix")
    assert "Comma_Decade_Totality" in ancestors
    assert "Comma_Fast_Control" not in ancestors
    imports = repository_proof_graph.theory_imports["Comma_Decade_Helix"]
    assert "Comma_Decade_Totality.Comma_Decade_Control" in imports
    assert all("Comma_Fast_Control" not in name for name in imports)


@pytest.mark.validation
@pytest.mark.parametrize(
    "target",
    (
        "Comma_Decade_Residual_Core",
        "Comma_Decade_Orbit",
        "Comma_Semantic_Boundary",
        "Comma_Decisive_Endpoint_Quotient",
        "Comma_CRT_Physical_Source_Closure",
        "Comma_CRT_All_Representatives",
    ),
)
def test_canonical_decade_owners_exclude_fuel_and_legacy_rectangle(
    target: str, repository_proof_graph: RepositoryProofGraph
) -> None:
    ancestors = session_ancestors(repository_proof_graph.sessions, target)
    assert "Comma_Decade_Totality" in ancestors
    assert ancestors.isdisjoint({"Comma_Fast_Control", "Comma_Decade_Legacy_Summary"})


@pytest.mark.validation
def test_retired_fuel_sessions_have_source_owned_replacements(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    assert {
        "Comma_Return_Induction",
        "Comma_Return_Engine",
        "Comma_Decade_Legacy_Summary",
        "Comma_Decade_Summary_Semantic",
        "Comma_Fast_Control",
        "Comma_Decade_Rank_Data",
        "Comma_Decade_Terminal_Data",
        "Comma_Future_Rank_Data",
        "Comma_Decade_Summary_Kernel",
        "Comma_Structural_Legacy_Bridge",
    }.isdisjoint(sessions)
    for target in ("Comma_CRT_Boundary_Action", "Comma_Selected_Return_Blocks"):
        ancestors = session_ancestors(sessions, target)
        assert "Comma_Semantic_Total_Macro" in ancestors
        assert "Comma_Fast_Control" not in ancestors
    assert "Comma_Source_Boundary_Receipt" in session_ancestors(
        sessions, "Comma_Selected_Return_Blocks"
    )


@pytest.mark.validation
def test_retired_rank_certificate_is_not_in_cylinder(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    cylinder = repository_proof_graph.sessions["Comma_Cylinder"]
    assert "Comma_Finite_Transition" in cylinder.theories
    assert "Comma_Future_Graph" not in cylinder.dependencies
    retired = "Comma_Checked_Ranks"
    assert all(
        theory.rsplit(".", 1)[-1] != retired
        for session in repository_proof_graph.sessions.values()
        for theory in session.theories
    )
    assert all(
        theory.rsplit(".", 1)[-1] != retired
        and all(name.rsplit(".", 1)[-1] != retired for name in imports)
        for theory, imports in repository_proof_graph.theory_imports.items()
    )


@pytest.mark.validation
def test_complete_crt_summary_uses_checked_source_and_receiving_guards(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    ancestors = session_ancestors(
        repository_proof_graph.sessions, "Comma_CRT_All_Representatives"
    )
    assert {
        "Comma_CRT_Arena_Publisher",
        "Comma_CRT_Guarded_Verifier",
        "Comma_CRT_Receipt_Interface",
    } <= ancestors
    assert ancestors.isdisjoint(
        {
            "Comma_Decade_Summary_Checked",
            "Comma_Fast_Totality",
            "Comma_Future_Rank_Data",
            "Comma_Future_Structural_Instance",
            "Comma_Total_Macro",
        }
    )


@pytest.mark.validation
def test_ordered_future_ports_use_physical_source_guards(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    ancestors = session_ancestors(sessions, "Comma_CRT_Ordered_Real_Future")
    assert {
        "Comma_CRT_Real_Heads_Source",
        "Comma_CRT_Ordered_Future_Ports",
        "Comma_CRT_Guarded_Verifier",
    } <= ancestors
    assert {
        "Comma_Decade_Summary_Checked",
        "Comma_Future_Structural_Instance",
        "Comma_Future_Rank_Data",
        "Comma_Total_Macro",
    }.isdisjoint(ancestors)


@pytest.mark.validation
def test_generic_branch_period_uses_semantic_return_without_round_executor(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    ancestors = session_ancestors(
        repository_proof_graph.sessions, "Comma_Branch_Period"
    )
    assert "Comma_Return_Path" in ancestors
    assert "Comma_Return_Induction" not in ancestors
    assert "Comma_Return_Engine" not in ancestors


@pytest.mark.validation
def test_concrete_return_consumes_checked_cycle_without_occurrence_replay(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    # The concrete publisher consumes the physical source-cycle owner directly;
    # it no longer runs the separate 314-occurrence return or branch checker.
    assert sessions["Comma_Branch_Period_Instance"].parent == "Comma_Return_Instance"
    assert sessions["Comma_Return_Instance"].parent == "Comma_Source_Cycle_Sibling"
    assert {
        "Comma_Branch_Period_Engine",
        "Comma_Total_Macro",
        "Comma_Future_Literal",
        "Comma_Future_Check",
        "Comma_Branch_Induction",
    }.isdisjoint(sessions)
    concrete = session_ancestors(sessions, "Comma_Branch_Period_Instance")
    assert "Comma_Ordered_Cycle_Path" in concrete
    assert "Comma_Source_Entry_Release" not in concrete
    assert "Comma_Ordered_Cycle_Path" in session_ancestors(
        sessions, "Comma_Source_Entry_Release"
    )
    return_path = (
        index.ISABELLE
        / "families/comma/audit/comma_return_instance/Comma_Return_Instance.thy"
    )
    _, imports = repository_proof_graph.headers[return_path]
    assert "Comma_Source_Cycle_Sibling.Comma_Source_Cycle_Sibling" in imports
    return_text = return_path.read_text(encoding="utf-8")
    assert "comma_source_cycle_ray_returns_bounded" in return_text
    assert "Comma_Return_Check.check" not in return_text
    assert "comma_nine_return_checked" not in return_text

    branch_path = (
        index.ISABELLE / "families/comma/audit/comma_branch_period_instance/"
        "Comma_Branch_Period_Instance.thy"
    )
    branch_text = branch_path.read_text(encoding="utf-8")
    assert "comma_nine_all_selected_z_siblings_no_infinite_path" in branch_text
    assert "comma_checked_cycle_selected_z_rejects_n" in branch_text
    assert "Comma_Branch_Period_Check.check" not in branch_text
    assert "comma_nine_safe_return_checked" not in branch_text

    branch = session_ancestors(sessions, "Comma_Branch_Instance")
    assert "Comma_Semantic_Branch_Z2" in branch
    assert branch.isdisjoint(
        {"Comma_Return_Engine", "Comma_Return_Induction", "Comma_Branch_Induction"}
    )


@pytest.mark.validation
def test_generic_return_and_selected_block_proofs_remain_registered(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    assert {"Comma_Branch_Period", "Comma_Selected_Return_Blocks"} <= sessions.keys()
    selected_ancestors = session_ancestors(sessions, "Comma_Selected_Return_Blocks")
    assert {
        "Comma_Branch_Period",
        "Comma_Source_Boundary_Receipt",
    } <= selected_ancestors
    assert {
        "Comma_Return_Engine",
        "Comma_Return_Induction",
        "Comma_Fast_Control",
    }.isdisjoint(selected_ancestors)
    block_session = sessions["Comma_Selected_Return_Blocks"]
    assert "Comma_Selected_Block_Smoke" in block_session.theories
    generic_return = (
        index.ISABELLE
        / "families/comma/audit/comma_branch_period/Comma_Branch_Period.thy"
    ).read_text(encoding="utf-8")
    assert "inductive comma_earliest_return_path" in generic_return
    assert "comma_semantic_boundary_terminates" in generic_return

    selected_blocks = (
        index.ISABELLE / "families/comma/audit/comma_selected_return_blocks/"
        "Comma_Selected_Return_Blocks.thy"
    ).read_text(encoding="utf-8")
    assert "comma_selected_block_N_certified" in selected_blocks
    assert "comma_selected_block_Z_certified" in selected_blocks
    smoke = (
        index.ISABELLE / "families/comma/audit/comma_selected_return_blocks/"
        "Comma_Selected_Block_Smoke.thy"
    ).read_text(encoding="utf-8")
    assert 'ML_file "selected_block_smoke.ML"' in smoke


@pytest.mark.validation
def test_source_totality_consumes_the_checked_summary_and_readout_bound(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    sessions = repository_proof_graph.sessions
    ancestors = session_ancestors(sessions, "Comma_CRT_Checked_Stop_Provider")
    assert {
        "Comma_CRT_All_Representatives",
        "Comma_CRT_Height_Bounds",
        "Comma_CRT_Compact_Summary",
        "Comma_Semantic_Total_Macro",
    } <= ancestors
    assert {
        "Comma_Total_Macro",
        "Comma_Fast_Rank_Check",
        "Comma_Future_Rank_Data",
        "Comma_Decade_Summary_Checked",
        "Comma_Semantic_Rank_Bridge",
        "Comma_Cylinder",
    }.isdisjoint(ancestors)
    assert {
        "Comma_Fast_Totality",
        "Comma_Fast_Decade_Rank",
        "Comma_Fast_Rank_Check",
        "Comma_Semantic_Rank_Bridge",
    }.isdisjoint(sessions)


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


@pytest.mark.validation
def test_complete_crt_outputs_consume_all_physical_head_families(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    ancestors = session_ancestors(
        repository_proof_graph.sessions, "Comma_CRT_Complete_Source_Outputs"
    )
    assert {
        "Comma_CRT_Source_Head_Projection",
        "Comma_CRT_Future_Head_Outcomes",
        "Comma_CRT_Future_Head_North_Nine",
        "Comma_CRT_Future_Head_Upper_Zero",
        "Comma_CRT_Future_Head_Five",
        "Comma_CRT_Future_Head_Zero_Five",
        "Comma_CRT_Future_Head_Four",
        "Comma_CRT_Future_Head_Seven",
        "Comma_CRT_Future_Head_North_Two",
        "Comma_CRT_Future_Head_North_Six_Eight",
        "Comma_CRT_Future_Head_Zero_Two_Three",
        "Comma_CRT_Future_Head_Zero_Six",
    } <= ancestors
    assert {
        "Comma_Decade_Summary_Checked",
        "Comma_Future_Structural_Check",
        "Comma_Future_Structural_Instance",
        "Comma_Future_Rank_Data",
        "Comma_Total_Macro",
    }.isdisjoint(ancestors)


@pytest.mark.validation
def test_north_seven_future_binds_the_checked_source_and_class_readers(
    repository_proof_graph: RepositoryProofGraph,
) -> None:
    ancestors = session_ancestors(
        repository_proof_graph.sessions, "Comma_CRT_N7_Full_Head"
    )
    assert {
        "Comma_CRT_Complete_Source_Outputs",
        "Comma_CRT_Class_Readers",
        "Comma_CRT_Indexed_Future_Payloads",
        "Comma_CRT_Ordered_Future_Ports",
    } <= ancestors
    assert {
        "Comma_Decade_Summary_Checked",
        "Comma_Future_Rank_Data",
        "Comma_Future_Structural_Check",
        "Comma_Future_Structural_Instance",
        "Comma_Total_Macro",
    }.isdisjoint(ancestors)
