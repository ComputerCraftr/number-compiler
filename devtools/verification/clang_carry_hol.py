"""Produce a HOL definition from an authenticated, supported Clang AST.

The importer and Clang are trusted frontends.  Emitting text is not an
Isabelle acceptance result; the resulting theory must be checked separately.
"""

import hashlib
from pathlib import Path
from typing import Any

from devtools.verification.clang_carry_ast import elaborate_relative_cell
from devtools.verification.clang_carry_join import HEADER, SOURCE, verify_portable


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
    return (
        r"""theory Clang_Imported_Relative_Cell
  imports Shared_Carry_Dynamics.Reflected_H_Cells
begin

text \<open>The trusted Clang and typed importer produced this definition.
  Division by zero and signed overflow are excluded by the calling contract.
  Kernel acceptance of this theory is a separate obligation.\<close>

definition clang_cxx_div :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clang_cxx_div a b =
    (if (a < 0) = (b < 0) then abs a div abs b else - (abs a div abs b))"

definition clang_cxx_rem :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clang_cxx_rem a b = a - clang_cxx_div a b * b"

definition clang_imported_relative_cell ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "clang_imported_relative_cell multiplier base left digit right =
    """
        + expression
        + r""""

ML \<open>
  val checked = @{thms clang_cxx_div_def clang_cxx_rem_def clang_imported_relative_cell_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted imported relative cell";
\<close>

end
"""
    )
