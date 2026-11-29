"""Guard the concrete comma writer bridge and its Isabelle symbol syntax."""

import ast
from collections.abc import Mapping

import pytest

from devtools.checks.isabelle_source_analysis import extract_isabelle_declarations
from devtools.checks.isabelle_syntax import Session
from devtools.paths import isabelle_root
from number_compiler.sequences.comma.future_authority import (
    GLOBAL_RELEASE_CLAIMS,
    GLOBAL_RELEASE_CONTRACT_ID,
    GLOBAL_RELEASE_SESSION_ID,
    GLOBAL_RELEASE_THEOREM_ID,
)

ISABELLE = isabelle_root()


def _assert_chart_python_contract(source: str) -> None:
    """Check executable chart branches inside their actual top-level owners."""
    tree = ast.parse(source)
    functions = {
        node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)
    }
    initial = functions["initial_chart"]
    loop = functions["chart_moves"]
    expected = ast.dump(
        ast.parse(
            'BoundaryChart("near", a - 1, 0, 1) if kind == "N" '
            'else BoundaryChart("entry", a, 0, 0)',
            mode="eval",
        ).body
    )
    assert any(
        isinstance(node, ast.Return)
        and node.value is not None
        and ast.dump(node.value) == expected
        for node in initial.body
    )
    defaults = dict(
        zip(
            (arg.arg for arg in loop.args.kwonlyargs),
            loop.args.kw_defaults,
            strict=True,
        )
    )
    grouped_default = defaults.get("grouped_near")
    assert isinstance(grouped_default, ast.Constant)
    assert grouped_default.value is False
    expected_step = ast.dump(
        ast.parse("move = chart_step(residue, chart, charge_bits=charge_bits)").body[0]
    )
    expected_guard = ast.dump(
        ast.parse(
            'grouped_near and chart.kind == "near" and chart.coordinate > '
            "10 * ((-chart.coordinate) % 10) + chart.leading + int(chart.leading < 9)",
            mode="eval",
        ).body
    )
    assert any(
        isinstance(node, ast.While)
        and isinstance(node.test, ast.Constant)
        and node.test.value is True
        and any(
            isinstance(branch, ast.If)
            and ast.dump(branch.test) == expected_guard
            and any(ast.dump(item) == expected_step for item in branch.orelse)
            for branch in node.body
        )
        for node in loop.body
    )


def test_chart_contract_rejects_comment_and_nested_function_decoys() -> None:
    source = """
def initial_chart(kind, a):
    return BoundaryChart("near", a - 1, 0, 1) if kind == "N" else BoundaryChart("entry", a, 0, 0)
def chart_moves(*, grouped_near=False):
    while True:
        if grouped_near and chart.kind == "near" and chart.coordinate > 10 * ((-chart.coordinate) % 10) + chart.leading + int(chart.leading < 9):
            pass
        else:
            move = chart_step(residue, chart, charge_bits=charge_bits)
"""
    _assert_chart_python_contract(source)
    for replacement in (
        "            pass  # move = chart_step(residue, chart, charge_bits=charge_bits)",
        "            def decoy():\n                move = chart_step(residue, chart, charge_bits=charge_bits)",
    ):
        with pytest.raises(AssertionError):
            _assert_chart_python_contract(
                source.replace(
                    "            move = chart_step(residue, chart, charge_bits=charge_bits)",
                    replacement,
                )
            )
    for changed in (
        source.replace("if grouped_near and chart.kind", "if False and chart.kind"),
        source.replace("while True:", "while False:"),
    ):
        with pytest.raises(AssertionError):
            _assert_chart_python_contract(changed)


def test_concrete_decade_summary_producer_bridge_is_registered(
    repository_sessions: Mapping[str, Session],
) -> None:
    future = repository_sessions["Comma_Semantic_Future_Instance"]
    assert "Comma_Semantic_Release" in future.theories
    assert GLOBAL_RELEASE_SESSION_ID == future.name
    assert GLOBAL_RELEASE_THEOREM_ID == (
        "Comma_Semantic_Release.comma_semantic_producer_global_release_contract"
    )
    assert GLOBAL_RELEASE_CONTRACT_ID == "comma-semantic-producer-global-release-v2"
    assert "producer-writer-point-and-prefix-refinement" in GLOBAL_RELEASE_CLAIMS
    assert "boundary-grouped-chart-termination" in GLOBAL_RELEASE_CLAIMS
    assert (
        "boundary-scalar-chart-to-published-macro-refinement" in GLOBAL_RELEASE_CLAIMS
    )

    release = (
        ISABELLE
        / "families/comma/comma_semantic_future_instance/Comma_Semantic_Release.thy"
    ).read_text()
    summary = (
        ISABELLE
        / "families/comma/comma_semantic_b1_instance/Comma_Semantic_Summary_Instance.thy"
    ).read_text()

    assert "comma_frontier_m204_weight r (comma_offset_orbit x)" in summary
    assert "comma_frontier_m204_exact_weight_from_checked_bellman" in summary
    summary_declarations = {
        item.name: item
        for item in extract_isabelle_declarations(
            summary,
            ISABELLE
            / "families/comma/comma_semantic_b1_instance/Comma_Semantic_Summary_Instance.thy",
        )
    }
    stop_bridge = summary_declarations["comma_semantic_b1_action_power_b32_stop242"]
    assert "comma_semantic_b1_action_b32_stop242_checked" in stop_bridge.body

    assert "comma_semantic_decade_summary_writer_release" in release
    summary_result_start = release.index(
        "definition comma_semantic_decade_writer_release_result"
    )
    summary_result_end = release.index(
        "definition comma_semantic_decade_partial_selection_result"
    )
    summary_contract = release[summary_result_start:summary_result_end]
    for contract_field in (
        "comma_semantic_decade_summary",
        "comma_decade_exact_summary",
        "comma_python_writer_run",
        "comma_python_published_weights",
        "comma_python_published_displacements",
        "length (comma_python_published_weights",
        "length (comma_python_published_displacements",
        "foldl comma_python_affine_add comma_python_affine_zero",
    ):
        assert contract_field in summary_contract
    assert (
        "comma_semantic_decade_writer_release_result p x h terminal events"
        in release[
            release.index(
                "theorem comma_semantic_decade_summary_writer_release_closed"
            ) :
        ]
    )
    assert "theorem comma_semantic_producer_global_release_contract:" in release
    release_declarations = {
        item.name
        for item in extract_isabelle_declarations(
            release,
            ISABELLE
            / "families/comma/comma_semantic_future_instance/Comma_Semantic_Release.thy",
        )
    }
    assert GLOBAL_RELEASE_THEOREM_ID.partition(".")[2] in release_declarations
    aggregate_start = release.index(
        "theorem comma_semantic_producer_global_release_contract:"
    )
    aggregate_end = release.index("ML \\<open>", aggregate_start)
    aggregate_contract = release[aggregate_start:aggregate_end]
    for release_field in (
        "comma_semantic_b32_boundary_chart_publisher_contract",
        "comma_python_grouped_chart_walk",
        "comma_semantic_b32_grouped_chart_terminates",
        "comma_semantic_decade_writer_release_result",
        "comma_semantic_decade_partial_selection_result",
        "comma_semantic_global_release_safety",
        "comma_decade_admitted",
        "path 412987859=19999999999",
        "comma_child",
    ):
        assert release_field in aggregate_contract

    boundary_start = release.index(
        "theorem comma_semantic_b32_boundary_chart_publisher_closed"
    )
    boundary_end = release.index(
        "theorem comma_semantic_b32_grouped_chart_terminates", boundary_start
    )
    boundary_bridge = release[boundary_start:boundary_end]
    for bridge_field in (
        "comma_python_scalar_chart_walk_to_first_terminal_walk",
        "comma_python_boundary_indexed_macro_fields",
        "comma_semantic_decade_summary_provider_exact",
        "comma_python_first_terminal_walk_result_unique",
        "comma_python_make_indexed_macro_output",
    ):
        assert bridge_field in boundary_bridge

    selection_start = release.index(
        "definition comma_semantic_decade_partial_selection_result"
    )
    selection_end = release.index(
        "theorem comma_semantic_decade_summary_writer_release:"
    )
    selection_contract = release[selection_start:selection_end]
    assert "comma_semantic_decade_writer_release_result" in selection_contract
    for contract_field in (
        "comma_prefix_lower_bound",
        "comma_python_cut_boundaries",
        "weights = comma_python_published_weights",
        "prefixes = map",
        "length weights = Suc (length fragments)",
        "length prefixes = Suc (length fragments)",
        "comma_python_fragment_scale_guard",
        "comma_python_fragment_event_cut",
        "comma_python_fragment_event_count",
        "comma_python_event_prefix_endpoint",
        "comma_chart_value",
        "comma_python_affine_evaluate",
        "comma_python_affine_denominator",
        "comma_python_affine_divides",
        "comma_python_published_displacements",
        "comma_python_fragment_weight_at_scale",
        "i < length fragments",
        "prefixes ! i < target",
        r"target \<le> prefixes ! Suc i",
        "comma_python_event_weight_prefix",
    ):
        assert contract_field in selection_contract
    selection_proof = release[
        release.index(
            "theorem comma_semantic_decade_writer_partial_selection:"
        ) : release.index(
            "theorem comma_semantic_decade_writer_partial_selection_closed"
        )
    ]
    assert (
        "comma_python_actual_writer_published_displacement_prefixes" in selection_proof
    )
    closed_selection = release[
        release.index(
            "theorem comma_semantic_decade_writer_partial_selection_closed"
        ) : release.index("ML \\<open>")
    ]
    assert "comma_semantic_decade_partial_selection_result" in closed_selection
    assert "\\<forall>p x target." in closed_selection
    assert "5 \\<le> p" in closed_selection
    assert "boundaries weights prefixes i" in closed_selection

    audit_start = release.index("val endpoints =")
    audit_end = release.index("\\<close>", audit_start)
    expected_audit = release[audit_start:audit_end]
    assert "require_symbolic_closed_expected_paths" in expected_audit
    for authority in (
        "comma_symbolic_b32_provider_exact",
        "comma_future_symbolic_crossing_ordered_children",
        "comma_future_m204_live_native",
        "comma_future_m204_ordered_source_native",
        "comma_symbolic_writer_exact",
        "comma_semantic_unique_infinite_decimal_root",
        "comma_semantic_concrete_source20_infinite_path",
        "comma_semantic_concrete_future_paths_agree",
        "comma_source20_to_fork_unique",
    ):
        assert authority in expected_audit
    for retired in (
        "comma_frontier_m204_bellman_native",
        "comma_future_m204_rank_native",
        "comma_python_first_terminal_walk_result_unique",
    ):
        assert retired not in expected_audit


def test_b32_bridge_covers_the_concrete_ungrouped_boundary_chart_loop() -> None:
    release = (
        ISABELLE
        / "families/comma/comma_semantic_future_instance/Comma_Semantic_Release.thy"
    ).read_text()
    theorem_name = "comma_semantic_b32_boundary_chart_loop_structurally_terminates"
    assert theorem_name in release
    start = release.index(f"theorem {theorem_name}:")
    end = release.index("\nlemma comma_python_writer_run_fragments_unique", start)
    bridge = release[start:end]
    for exact_bridge_step in (
        "5 \\<le> p",
        "2 \\<le> a",
        "a \\<le> 9",
        "comma_semantic_decade_summary_provider_exact",
        "comma_python_boundary_indexed_trace",
        "comma_indexed_trace_to_python_first_terminal_walk",
        "comma_indexed_trace_is_refined",
        "comma_refined_indexed_trace",
    ):
        assert exact_bridge_step in bridge

    coefficients = (
        ISABELLE
        / "families/comma/comma_semantic_future_instance/Comma_Semantic_Producer_Coefficients.thy"
    ).read_text()
    producer_bridge_start = coefficients.index(
        "theorem comma_python_boundary_indexed_trace:"
    )
    producer_bridge_end = coefficients.index(
        "\ntheorem comma_python_boundary_indexed_macro_fields", producer_bridge_start
    )
    producer_bridge = coefficients[producer_bridge_start:producer_bridge_end]
    for crossing_step in (
        "comma_round_close_crossing_phase",
        "comma_round_weighted_prefix_indexed_trace_continue",
        "comma_indexed_trace_shift_position",
    ):
        assert crossing_step in producer_bridge

    chart_source = (
        ISABELLE.parent.parent / "src/number_compiler/sequences/comma/boundary_chart.py"
    ).read_text()
    _assert_chart_python_contract(chart_source)


def test_producer_near_increment_uses_one_isabelle_exists_symbol() -> None:
    producer = (
        ISABELLE
        / "families/comma/comma_semantic_future_instance/Comma_Semantic_Producer_Record_Refinement.thy"
    ).read_text()
    marker = "definition comma_python_fragment_record_matches"
    start = producer.index(marker)
    end = producer.index("\n\ntext", start)
    declaration = producer[start:end]

    assert r"(\<exists>increment." in declaration
    assert r"(\\<exists>increment." not in declaration


def test_grouped_chart_termination_uses_the_checked_scalar_continuation(
    repository_sessions: Mapping[str, Session],
) -> None:
    future = repository_sessions["Comma_Semantic_Future_Instance"]
    assert future.theories.index(
        "Comma_Python_Grouped_Near_Refinement"
    ) < future.theories.index("Comma_Python_Grouped_Chart_Refinement")
    assert future.theories.index(
        "Comma_Python_Grouped_Chart_Refinement"
    ) < future.theories.index("Comma_Semantic_Release")
    owner = ISABELLE / "families/comma/comma_semantic_future_instance"
    grouped = (owner / "Comma_Python_Grouped_Chart_Refinement.thy").read_text()
    for contract in (
        "comma_python_grouped_chart_walk_of_scalar",
        "comma_python_scalar_chart_walk_cut_near_prefix",
        "length suffix_moves < length scalar_moves",
        "comma_round_weighted_prefix p (p mod 924)",
        "comma_python_chart_literal_increment macro = h - ?t",
        "Thm_Deps.all_oracles",
    ):
        assert contract in grouped
    release = (owner / "Comma_Semantic_Release.thy").read_text()
    start = release.index("theorem comma_semantic_b32_grouped_chart_terminates:")
    end = release.index("\nlemma comma_python_writer_run_fragments_unique", start)
    bridge = release[start:end]
    assert "comma_semantic_b32_scalar_chart_terminates" in bridge
    assert (
        "comma_python_grouped_chart_walk_of_scalar[OF scalar exponent admitted]"
        in bridge
    )
    assert "= Some outcome" in bridge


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
