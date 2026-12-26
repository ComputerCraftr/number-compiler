"""Produce a HOL definition from an authenticated, supported Clang AST.

The importer and Clang are trusted frontends.  Emitting text is not an
Isabelle acceptance result; the resulting theory must be checked separately.
"""

import hashlib
from pathlib import Path
from typing import Any

from devtools.verification.clang_carry_ast import elaborate_relative_cell
from devtools.verification.clang_carry_join import HEADER, SOURCE, verify_portable

_TEMPLATE = Path(
    "proofs/isabelle/shared/arithmetic/clang_carry/Clang_Imported_Relative_Cell.thy.in"
)
_EXPRESSION_MARKER = "@CLANG_CARRY_EXPRESSION@"


def render_relative_cell_theory(template: str, expression: str) -> str:
    """Fill the single source-derived expression in the tracked theory template."""
    if template.count(_EXPRESSION_MARKER) != 1:
        raise ValueError("carry theory template must contain one expression marker")
    return template.replace(_EXPRESSION_MARKER, expression)


def relative_cell_theory(
    proposal: dict[str, Any], repo: Path, wheel: Path, *, expected_sha256: str
) -> str:
    """Emit a narrow theory only after the original wheel join revalidates."""
    verify_portable(proposal, repo, wheel, expected_sha256=expected_sha256)
    if proposal.get("schema") not in (2, 3):
        raise ValueError("theory import requires a checked caller and link")
    dependencies = dict(proposal["source_dependencies"])
    for path in (HEADER, SOURCE):
        if hashlib.sha256((repo / path).read_bytes()).hexdigest() != dependencies[path]:
            raise ValueError("live theory source differs from the captured source")
    expression = elaborate_relative_cell(proposal["ast"])
    return render_relative_cell_theory((repo / _TEMPLATE).read_text(), expression)
