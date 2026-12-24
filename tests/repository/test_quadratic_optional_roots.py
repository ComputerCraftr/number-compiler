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
