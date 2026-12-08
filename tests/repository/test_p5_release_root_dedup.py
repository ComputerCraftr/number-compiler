"""Keep the P5 root reduction subordinate to checked theory coverage."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from shutil import copy2

import pytest

from devtools.checks.isabelle_registry import (
    discover_sessions,
    release_proof_roots,
    select_proof_sessions,
)
from devtools.checks.isabelle_release_dedup import covered_competing_trace_roots
from devtools.checks.isabelle_syntax import Session, session_dependency_closure

_ROOT = Path(__file__).resolve().parents[2] / "proofs/isabelle"
_EVIDENCE = "Comma_P5_Competing_Evidence"
_TRACES = tuple(f"Comma_P5_Competing_Trace_{index:02}" for index in range(18))


@pytest.fixture
def source_copy(tmp_path: Path) -> tuple[Path, tuple[Session, ...]]:
    sessions = discover_sessions(_ROOT)
    paths = (
        Path("families/comma/source_cycle/ROOT"),
        next(session.directory for session in sessions if session.name == _EVIDENCE)
        / f"{_EVIDENCE}.thy",
    )
    for path in paths:
        (tmp_path / path).parent.mkdir(parents=True, exist_ok=True)
        copy2(_ROOT / path, tmp_path / path)
    return tmp_path, sessions


def test_p5_dedup_keeps_theory_closure_and_explicit_selection() -> None:
    sessions = discover_sessions(_ROOT)
    old = release_proof_roots(sessions)
    roots = release_proof_roots(sessions, root=_ROOT)
    assert set(old) - set(roots) == set(_TRACES)
    assert _EVIDENCE in roots
    assert set(session_dependency_closure(sessions, old)) == set(
        session_dependency_closure(sessions, roots)
    )
    _, requested, selection = select_proof_sessions(_ROOT, (_TRACES[0],))
    assert requested == (_TRACES[0],)
    assert selection[-1] == _TRACES[0]
    assert all(
        session.name in roots
        for session in sessions
        if session.name.startswith("Comma_P5_Genuine_Trace_")
    )


@pytest.mark.parametrize(
    "mutation", ["import", "extra_theory", "auxiliary", "parent", "options"]
)
def test_p5_dedup_fails_closed_on_lost_coverage(
    source_copy: tuple[Path, tuple[Session, ...]], mutation: str
) -> None:
    root, sessions = source_copy
    assert covered_competing_trace_roots(root, sessions) == frozenset(_TRACES)
    if mutation == "import":
        evidence = next(session for session in sessions if session.name == _EVIDENCE)
        path = root / evidence.directory / f"{_EVIDENCE}.thy"
        text = path.read_text()
        path.write_text(text.replace(f"    {_TRACES[0]}.{_TRACES[0]}\n", ""))
    elif mutation == "options":
        path = root / "families/comma/source_cycle/ROOT"
        text = path.read_text()
        marker = f'session {_TRACES[0]} in "source/comma_p5_competing_trace_00"'
        start = text.index(marker)
        path.write_text(
            text[:start]
            + text[start:].replace(
                "quick_and_dirty = false", "quick_and_dirty = true", 1
            )
        )
    elif mutation == "extra_theory":
        sessions = tuple(
            replace(session, theories=(*session.theories, "Extra"))
            if session.name == _TRACES[0]
            else session
            for session in sessions
        )
    elif mutation == "auxiliary":
        sessions = tuple(
            replace(
                session,
                dependencies=tuple(
                    name for name in session.dependencies if name != _TRACES[0]
                ),
            )
            if session.name == _EVIDENCE
            else session
            for session in sessions
        )
    else:
        sessions = (
            *sessions,
            Session("ParentConsumer", Path("example"), _TRACES[0], (), ("Example",)),
        )
    assert covered_competing_trace_roots(root, sessions) == frozenset()
    assert set(_TRACES) <= set(release_proof_roots(sessions, root=root))
