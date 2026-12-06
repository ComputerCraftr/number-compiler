"""Read-only values shared by repository-level Isabelle ancestry tests."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from typing import NamedTuple

from devtools.checks import isabelle_syntax


class RepositoryProofGraph(NamedTuple):
    sessions: Mapping[str, isabelle_syntax.Session]
    headers: Mapping[Path, tuple[str, tuple[str, ...]]]
    theory_imports: Mapping[str, tuple[str, ...]]


def session_ancestors(
    sessions: Mapping[str, isabelle_syntax.Session], target: str
) -> set[str]:
    """Include the registered target and its transitive repository dependencies."""
    ancestors: set[str] = set()
    pending = [target]
    while pending:
        name = pending.pop()
        if name in ancestors or name not in sessions:
            continue
        ancestors.add(name)
        session = sessions[name]
        pending.extend((session.parent, *session.dependencies))
    return ancestors
