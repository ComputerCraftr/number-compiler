"""Recognize one checked auxiliary-theory coverage relation in release roots."""

from __future__ import annotations

import re
from pathlib import Path

from devtools.checks.isabelle_syntax import (
    Session,
    mask_comments,
    parse_theory_header,
    root_option_assignments,
)

_EVIDENCE = "Comma_P5_Competing_Evidence"
_TRACES = tuple(f"Comma_P5_Competing_Trace_{index:02}" for index in range(18))
_BASE = Path("families/comma/source_cycle")
_REGISTRATION = _BASE / "ROOT"


def _options(registration: str, session: str) -> tuple[tuple[str, str], ...]:
    """Read the literal session block; unknown or duplicate declarations refuse."""
    clean = mask_comments(registration)
    starts = list(re.finditer(r"(?m)^session\s+([A-Za-z0-9_]+)\b", clean))
    indices = [index for index, match in enumerate(starts) if match.group(1) == session]
    if len(indices) != 1:
        raise ValueError(f"{session}: missing or duplicate session block")
    index = indices[0]
    start = starts[index].start()
    end = starts[index + 1].start() if index + 1 < len(starts) else len(clean)
    return tuple(
        (entry.name, entry.value) for entry in root_option_assignments(clean[start:end])
    )


def covered_competing_trace_roots(
    root: Path, sessions: tuple[Session, ...]
) -> frozenset[str]:
    """Omit only complete standalone traces explicitly checked by P5 evidence.

    A failed structural check keeps every standalone root. Isabelle remains the
    proof authority, and explicit per-session selection is never affected.
    """
    indexed = {session.name: session for session in sessions}
    if _EVIDENCE not in indexed or any(name not in indexed for name in _TRACES):
        return frozenset()
    evidence = indexed[_EVIDENCE]
    if (
        evidence.directory != _BASE / "source/comma_p5_competing_evidence"
        or evidence.theories != (_EVIDENCE,)
        or not set(_TRACES) <= set(evidence.dependencies)
    ):
        return frozenset()
    if any(session.parent in _TRACES for session in sessions):
        return frozenset()
    try:
        registration = (root / _REGISTRATION).read_text(encoding="utf-8")
        options = _options(registration, _EVIDENCE)
        if options != (("document", "false"), ("quick_and_dirty", "false")):
            return frozenset()
        for name in _TRACES:
            trace = indexed[name]
            expected_directory = _BASE / "source" / name.lower()
            if (
                trace.directory != expected_directory
                or trace.parent != "Comma_P5_Competing_Trace_Protocol"
                or trace.theories != (name,)
                or _options(registration, name) != options
            ):
                return frozenset()
        theory = root / evidence.directory / f"{_EVIDENCE}.thy"
        theory_name, imports = parse_theory_header(
            theory.read_text(encoding="utf-8"), theory
        )
        if theory_name != _EVIDENCE or not {
            f"{name}.{name}" for name in _TRACES
        } <= set(imports):
            return frozenset()
    except (OSError, ValueError):
        return frozenset()
    return frozenset(_TRACES)
