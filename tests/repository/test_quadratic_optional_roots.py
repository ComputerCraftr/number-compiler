"""Optional height sessions preserve existing release roots and closure."""

from collections.abc import Collection
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from devtools.checks.isabelle_optional_quadratic import OPTIONAL_QUADRATIC_SESSIONS
from devtools.checks.isabelle_registry import (
    discover_sessions,
    release_proof_roots,
    select_proof_sessions,
)
from devtools.checks.isabelle_syntax import Session, session_dependency_closure

# Independent of the production allowlist. New roots require explicit review.
EXPECTED_OPTIONAL_SESSIONS = (
    "Double_Reverse_Height_Extension",
    "Double_Reverse_Height_Inputs",
    "Double_Reverse_Height_Bracket",
    "Double_Reverse_Height_Bits0_459",
    "Double_Reverse_Height_Bits0_684",
    "Double_Reverse_Height_Bits0_855",
    "Double_Reverse_Height_Bits0",
    "Double_Reverse_Height_Scale",
    "Double_Reverse_Height_Sources",
    "Double_Reverse_Height_Mask",
    "Double_Reverse_Height_Stream",
    "Double_Reverse_Quadratic_Bridge",
    "Double_Reverse_Quadratic_Interval_Adapter",
    "Double_Reverse_Quadratic_Source",
    "Double_Reverse_Quadratic_Y123_Source",
    "Double_Reverse_Quadratic_Y1_Irrational",
    "Double_Reverse_Quadratic_Y1_CF",
    "Double_Reverse_Quadratic_Y1_CF_Contraction",
    "Double_Reverse_Quadratic_Y1_CF_Continuant",
    "Double_Reverse_Quadratic_Decimal_Prefix",
    "Double_Reverse_Quadratic_Mask_Prefix",
    "Double_Reverse_Quadratic_Y1_Prefix",
    "Double_Reverse_Quadratic_Y2_Prefix",
    "Double_Reverse_Quadratic_Y3_Prefix",
    "Double_Reverse_Quadratic_Scaled_Hull",
    "Double_Reverse_Height_Rows",
    "Double_Reverse_Quadratic_Y1_Inputs",
    "Double_Reverse_Quadratic_Y1_Row0",
    "Double_Reverse_Quadratic_Y1_Row1",
    "Double_Reverse_Quadratic_Y1_Det",
    "Double_Reverse_Height_Dot",
    "Double_Reverse_Quadratic_Y1_Gram00",
    "Double_Reverse_Quadratic_Y1_Gram01",
    "Double_Reverse_Quadratic_Y1_Gram11",
    "Double_Reverse_Quadratic_Gram_Product",
    "Double_Reverse_Quadratic_Y1_Diag",
    "Double_Reverse_Quadratic_Y1_GramCross",
    "Double_Reverse_Quadratic_Y1_Threshold",
    "Double_Reverse_Quadratic_Y1_Minors",
    "Double_Reverse_Quadratic_Y1_Source_Product",
    "Double_Reverse_Quadratic_Y1_Cross",
    "Double_Reverse_Quadratic_Y1_Approx",
    "Double_Reverse_Quadratic_Y1_Third_Minor",
    "Double_Reverse_Quadratic_Y1_Certificate",
    "Double_Reverse_Quadratic_Endpoint_Tools",
    "Double_Reverse_Quadratic_Y1_Lower",
    "Double_Reverse_Quadratic_Y1_Upper",
    "Double_Reverse_Quadratic_Y2_Lower",
    "Double_Reverse_Quadratic_Y2_Upper",
    "Double_Reverse_Quadratic_Y2_Interval",
    "Double_Reverse_Quadratic_Y2_Inputs",
    "Double_Reverse_Quadratic_Y3_Lower",
    "Double_Reverse_Quadratic_Y3_Upper",
    "Double_Reverse_Quadratic_Y3_Interval",
    "Double_Reverse_Quadratic_Y3_Inputs",
    "Double_Reverse_Quadratic_Y1_Error",
    "Double_Reverse_Quadratic_Y2_Error",
    "Double_Reverse_Quadratic_Y3_Error",
    "Double_Reverse_Quadratic_Hull",
    "Double_Reverse_Quadratic_Prefix",
    "Double_Reverse_Quadratic_Sound",
    "Double_Reverse_Quadratic_General_Sound",
    "Double_Reverse_Quadratic_Mask",
    "Double_Reverse_Height_Assembly",
    "Double_Reverse_Height_Bits1_459",
    "Double_Reverse_Height_Bits1_684",
    "Double_Reverse_Height_Bits1_855",
    "Double_Reverse_Height_Bits1",
    "Double_Reverse_Height_Bits2_459",
    "Double_Reverse_Height_Bits2_684",
    "Double_Reverse_Height_Bits2_855",
    "Double_Reverse_Height_Bits2",
    "Double_Reverse_Height_Bits3_459",
    "Double_Reverse_Height_Bits3_684",
    "Double_Reverse_Height_Bits3_855",
    "Double_Reverse_Height_Bits3",
)


def test_release_proof_roots_preserve_comma_artifact_dependencies() -> None:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    release = release_proof_roots(sessions)
    closure = set(session_dependency_closure(sessions, release))
    for artifact in (
        "Comma_Source_Cycle_Release",
        "Comma_Source_Entry_Release",
        "Comma_Packed_Entry_Band",
    ):
        assert artifact in release
        assert set(session_dependency_closure(sessions, (artifact,))) <= closure
    outside_release = {
        session.name
        for session in sessions
        if session.directory.parts[:2] != ("families", "comma")
        and session.name not in closure
    }
    assert outside_release == set(EXPECTED_OPTIONAL_SESSIONS)
    for optional in (
        "Comma_CRT_Checked_Stop_Provider",
        "Comma_Bounded_Decade_Regression",
        "Comma_Bounded_Decade_Regression_Level2",
    ):
        assert optional not in closure
        assert optional in session_dependency_closure(sessions, (optional,))
    source_summary = set(
        session_dependency_closure(sessions, ("Comma_CRT_Checked_Stop_Provider",))
    )
    assert {
        "Comma_CRT_Compact_Summary",
        "Comma_CRT_All_Representatives",
    } <= source_summary
    assert "Comma_Decade_Summary_Checked" not in source_summary


def test_optional_height_roots_preserve_release_and_explicit_selection() -> None:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    old = tuple(s for s in sessions if s.name not in OPTIONAL_QUADRATIC_SESSIONS)
    current_roots = release_proof_roots(sessions, root=root)
    original_roots = release_proof_roots(old, root=root)
    assert current_roots == original_roots
    assert set(session_dependency_closure(sessions, current_roots)) == set(
        session_dependency_closure(old, original_roots)
    )
    targets = EXPECTED_OPTIONAL_SESSIONS
    assert set(targets) == set(OPTIONAL_QUADRATIC_SESSIONS)
    # Resolve all explicit names against one immutable registry snapshot.
    declared, requested, flags = select_proof_sessions(root, targets)
    assert declared == sessions
    assert requested == targets
    assert flags == ("-d", str(root), *targets)
    assert set(targets).isdisjoint(current_roots)
    assert set(targets) <= {session.name for session in declared}
    with patch(
        "devtools.checks.isabelle_registry.discover_sessions", return_value=sessions
    ):
        for target in targets:
            _, single, selection = select_proof_sessions(root, (target,))
            assert single == (target,)
            assert selection == ("-d", str(root), target)
            assert target in session_dependency_closure(sessions, single)
    dependency = targets[0]
    hypothetical = Session(
        "Hypothetical_Release_Uses_Quadratic",
        Path("families/double_reverse/hypothetical"),
        "HOL",
        (dependency,),
        ("Hypothetical",),
    )
    augmented = (*sessions, hypothetical)
    roots = release_proof_roots(augmented, root=root)
    assert hypothetical.name in roots
    assert dependency in session_dependency_closure(augmented, roots)
    moved = tuple(
        replace(s, directory=Path("families/double_reverse/renamed"))
        if s.name == dependency
        else s
        for s in sessions
    )
    assert dependency in release_proof_roots(moved, root=root)


def _quadratic_session_index() -> tuple[tuple[Session, ...], dict[str, Session]]:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    by_name = {session.name: session for session in sessions}
    return sessions, by_name


def _assert_other_mask_prefixes_absent(closure: Collection[str], selected: int) -> None:
    for other in {1, 2, 3} - {selected}:
        assert not any(
            name.startswith(f"Double_Reverse_Height_Bits{other}") for name in closure
        )


def test_other_mask_prefixes_have_independent_parent_paths() -> None:
    sessions, by_name = _quadratic_session_index()
    names = {
        f"Double_Reverse_Height_Bits{i}{suffix}"
        for i in (1, 2, 3)
        for suffix in ("_459", "_684", "_855", "")
    }
    for i in (1, 2, 3):
        prefix = f"Double_Reverse_Height_Bits{i}"
        assert by_name[prefix + "_459"].parent == "Double_Reverse_Height_Stream"
        assert by_name[prefix + "_684"].parent == prefix + "_459"
        assert by_name[prefix + "_855"].parent == prefix + "_684"
        assert by_name[prefix].parent == prefix + "_855"
        closure = session_dependency_closure(sessions, (prefix,))
        assert "Double_Reverse_Quadratic_Y123_Source" not in closure
        _assert_other_mask_prefixes_absent(closure, i)
    moved = tuple(
        replace(session, directory=Path("families/double_reverse/renamed"))
        if session.name in names
        else session
        for session in sessions
    )
    assert names <= set(release_proof_roots(moved))
    for i in (1, 2, 3):
        dependency = f"Double_Reverse_Height_Bits{i}"
        consumer = Session(
            f"Hypothetical_Mask_{i}_Consumer",
            Path(f"families/double_reverse/hypothetical_mask_{i}"),
            "HOL",
            (dependency,),
            ("Hypothetical",),
        )
        augmented = (*sessions, consumer)
        assert consumer.name in release_proof_roots(augmented)
        assert dependency in session_dependency_closure(augmented, (consumer.name,))


def _assert_independent_helper(sessions: tuple[Session, ...], helper: str) -> None:
    helper_closure = set(session_dependency_closure(sessions, (helper,)))
    assert "Double_Reverse_Height_Inputs" not in helper_closure
    assert not any(
        name.startswith("Double_Reverse_Height_Bits") for name in helper_closure
    )


def test_quadratic_output_prefixes_keep_independent_witness_parents() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Quadratic_Mask_Prefix"
    _assert_independent_helper(sessions, helper)
    for i in (1, 2, 3):
        target = f"Double_Reverse_Quadratic_Y{i}_Prefix"
        assert by_name[target].parent == f"Double_Reverse_Height_Bits{i}"
        closure = set(session_dependency_closure(sessions, (target,)))
        assert {
            helper,
            "Double_Reverse_Quadratic_Y123_Source",
            "Double_Reverse_Quadratic_Decimal_Prefix",
            f"Double_Reverse_Height_Bits{i}",
        } <= closure
        _assert_other_mask_prefixes_absent(closure, i)


def test_scaled_output_endpoints_stay_independent_and_optional() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Quadratic_Scaled_Hull"
    helper_closure = set(session_dependency_closure(sessions, (helper,)))
    assert not any(
        name.startswith("Double_Reverse_Height_Bits") for name in helper_closure
    )
    for i in (1, 2, 3):
        target = f"Double_Reverse_Quadratic_Y{i}_Error"
        assert by_name[target].parent == f"Double_Reverse_Quadratic_Y{i}_Prefix"
        closure = set(session_dependency_closure(sessions, (target,)))
        assert {helper, f"Double_Reverse_Height_Bits{i}"} <= closure
        assert "Double_Reverse_Quadratic_Endpoint_Tools" not in closure
        assert "Double_Reverse_Height_Rows" not in closure
        _assert_other_mask_prefixes_absent(closure, i)


def _assert_no_height_witnesses(sessions: tuple[Session, ...], helper: str) -> None:
    helper_closure = set(session_dependency_closure(sessions, (helper,)))
    assert "Double_Reverse_Height_Rows" not in helper_closure
    assert not any(
        name.startswith("Double_Reverse_Height_Bits") for name in helper_closure
    )


def test_endpoint_squares_use_shared_checker_without_sibling_witnesses() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Quadratic_Endpoint_Tools"
    assert by_name[helper].parent == "Double_Reverse_Height_Extension"
    _assert_no_height_witnesses(sessions, helper)
    for i in (1, 2, 3):
        lower = f"Double_Reverse_Quadratic_Y{i}_Lower"
        upper = f"Double_Reverse_Quadratic_Y{i}_Upper"
        assert by_name[lower].parent == f"Double_Reverse_Quadratic_Y{i}_Error"
        assert by_name[upper].parent == lower
        closure = set(session_dependency_closure(sessions, (upper,)))
        assert {helper, lower, f"Double_Reverse_Height_Bits{i}"} <= closure
        assert "Double_Reverse_Height_Rows" not in closure
        _assert_other_mask_prefixes_absent(closure, i)


def test_y1_rows_are_optional_and_do_not_import_other_witnesses() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Height_Rows"
    assert by_name[helper].parent == "Double_Reverse_Height_Extension"
    _assert_independent_helper(sessions, helper)
    inputs = "Double_Reverse_Quadratic_Y1_Inputs"
    row0 = "Double_Reverse_Quadratic_Y1_Row0"
    row1 = "Double_Reverse_Quadratic_Y1_Row1"
    assert by_name[inputs].parent == "Double_Reverse_Quadratic_Y1_Upper"
    assert by_name[row0].parent == inputs
    assert by_name[row1].parent == row0
    closure = set(session_dependency_closure(sessions, (row1,)))
    assert {helper, inputs, row0, "Double_Reverse_Height_Bits1"} <= closure
    _assert_other_mask_prefixes_absent(closure, 1)
    determinant = "Double_Reverse_Quadratic_Y1_Det"
    assert by_name[determinant].parent == inputs
    det_closure = set(session_dependency_closure(sessions, (determinant,)))
    assert inputs in det_closure
    assert row0 not in det_closure
    assert row1 not in det_closure
    assert not any("_Gram" in name for name in det_closure)
    _assert_other_mask_prefixes_absent(det_closure, 1)


def _assert_y1_chain(
    sessions: tuple[Session, ...],
    by_name: dict[str, Session],
    helper: str,
    parent: str,
    suffixes: tuple[str, ...],
) -> None:
    for suffix in suffixes:
        target = f"Double_Reverse_Quadratic_Y1_{suffix}"
        assert by_name[target].parent == parent
        closure = set(session_dependency_closure(sessions, (target,)))
        assert {helper, "Double_Reverse_Height_Bits1"} <= closure
        assert "Double_Reverse_Quadratic_Y1_Det" not in closure
        _assert_other_mask_prefixes_absent(closure, 1)
        parent = target


def test_y1_gram_chain_reuses_rows_without_other_witnesses() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Height_Dot"
    assert by_name[helper].parent == "Double_Reverse_Height_Rows"
    helper_closure = set(session_dependency_closure(sessions, (helper,)))
    assert not any(
        name.startswith("Double_Reverse_Height_Bits") for name in helper_closure
    )
    _assert_y1_chain(
        sessions,
        by_name,
        helper,
        "Double_Reverse_Quadratic_Y1_Row1",
        ("Gram00", "Gram01", "Gram11"),
    )


def test_y1_minor_chain_keeps_determinant_independent() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Quadratic_Gram_Product"
    assert by_name[helper].parent == "Double_Reverse_Height_Extension"
    _assert_independent_helper(sessions, helper)
    _assert_y1_chain(
        sessions,
        by_name,
        helper,
        "Double_Reverse_Quadratic_Y1_Gram11",
        ("Diag", "GramCross", "Threshold", "Minors"),
    )


def test_y1_approximation_inherits_minors_without_determinant_replay() -> None:
    sessions, by_name = _quadratic_session_index()
    parent = "Double_Reverse_Quadratic_Y1_Minors"
    for suffix in ("Source_Product", "Cross", "Approx"):
        target = f"Double_Reverse_Quadratic_Y1_{suffix}"
        assert by_name[target].parent == parent
        closure = set(session_dependency_closure(sessions, (target,)))
        assert "Double_Reverse_Quadratic_Y1_Minors" in closure
        assert "Double_Reverse_Quadratic_Y1_Det" not in closure
        _assert_other_mask_prefixes_absent(closure, 1)
        parent = target


def test_y1_certificate_joins_only_its_checked_witness() -> None:
    sessions, by_name = _quadratic_session_index()
    third = "Double_Reverse_Quadratic_Y1_Third_Minor"
    certificate = "Double_Reverse_Quadratic_Y1_Certificate"
    assert by_name[third].parent == "Double_Reverse_Quadratic_Y1_Approx"
    assert by_name[certificate].parent == third
    closure = set(session_dependency_closure(sessions, (certificate,)))
    assert {
        "Double_Reverse_Quadratic_Y1_Det",
        "Double_Reverse_Quadratic_General_Sound",
        "Double_Reverse_Height_Assembly",
        third,
    } <= closure
    _assert_other_mask_prefixes_absent(closure, 1)


def test_quadratic_interval_bindings_keep_witnesses_independent() -> None:
    sessions, by_name = _quadratic_session_index()
    helper = "Double_Reverse_Quadratic_Interval_Adapter"
    assert by_name[helper].parent == "Double_Reverse_Quadratic_Bridge"
    _assert_independent_helper(sessions, helper)
    for i in (2, 3):
        target = f"Double_Reverse_Quadratic_Y{i}_Interval"
        assert by_name[target].parent == f"Double_Reverse_Quadratic_Y{i}_Upper"
        closure = set(session_dependency_closure(sessions, (target,)))
        assert {helper, f"Double_Reverse_Height_Bits{i}"} <= closure
        _assert_other_mask_prefixes_absent(closure, i)
        inputs = f"Double_Reverse_Quadratic_Y{i}_Inputs"
        assert by_name[inputs].parent == target
        input_closure = set(session_dependency_closure(sessions, (inputs,)))
        assert {target, "Double_Reverse_Height_Rows"} <= input_closure
        _assert_other_mask_prefixes_absent(input_closure, i)


def test_y1_irrationality_leaf_uses_source_without_witness_inputs() -> None:
    sessions, by_name = _quadratic_session_index()
    target = "Double_Reverse_Quadratic_Y1_Irrational"
    assert by_name[target].parent == "Double_Reverse_Quadratic_Y123_Source"
    cf = "Double_Reverse_Quadratic_Y1_CF"
    assert by_name[cf].parent == target
    assert target in session_dependency_closure(sessions, (cf,))
    contraction = "Double_Reverse_Quadratic_Y1_CF_Contraction"
    assert by_name[contraction].parent == cf
    assert cf in session_dependency_closure(sessions, (contraction,))
    continuant = "Double_Reverse_Quadratic_Y1_CF_Continuant"
    assert by_name[continuant].parent == contraction
    assert contraction in session_dependency_closure(sessions, (continuant,))
    _assert_no_height_witnesses(sessions, target)
