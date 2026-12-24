"""Optional height sessions preserve existing release roots and closure."""

from dataclasses import replace
from pathlib import Path

from devtools.checks.isabelle_optional_quadratic import OPTIONAL_QUADRATIC_SESSIONS
from devtools.checks.isabelle_registry import (
    discover_sessions,
    release_proof_roots,
    select_proof_sessions,
)
from devtools.checks.isabelle_syntax import Session, session_dependency_closure


def test_optional_height_roots_preserve_release_and_explicit_selection() -> None:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    old = tuple(s for s in sessions if s.name not in OPTIONAL_QUADRATIC_SESSIONS)
    assert release_proof_roots(sessions, root=root) == release_proof_roots(
        old, root=root
    )
    assert set(
        session_dependency_closure(sessions, release_proof_roots(sessions, root=root))
    ) == set(session_dependency_closure(old, release_proof_roots(old, root=root)))
    targets = tuple(
        "Double_Reverse_Height_" + x
        for x in (
            "Extension",
            "Inputs",
            "Bracket",
            "Bits0_459",
            "Bits0_684",
            "Bits0_855",
            "Bits0",
            "Scale",
            "Sources",
            "Mask",
            "Stream",
        )
    )
    targets += tuple(
        "Double_Reverse_Quadratic_" + x
        for x in (
            "Bridge",
            "Source",
            "Hull",
            "Prefix",
            "Sound",
            "General_Sound",
            "Mask",
        )
    ) + ("Double_Reverse_Height_Assembly",)
    targets += tuple(
        f"Double_Reverse_Height_Bits{i}{suffix}"
        for i in (1, 2, 3)
        for suffix in ("_459", "_684", "_855", "")
    )
    assert set(targets) == set(OPTIONAL_QUADRATIC_SESSIONS)
    for target in targets:
        _, requested, _ = select_proof_sessions(root, (target,))
        assert requested == (target,)
        assert target not in release_proof_roots(sessions, root=root)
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


def test_other_mask_prefixes_have_independent_parent_paths() -> None:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    by_name = {session.name: session for session in sessions}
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
        for other in {1, 2, 3} - {i}:
            assert not any(
                name.startswith(f"Double_Reverse_Height_Bits{other}")
                for name in closure
            )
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
