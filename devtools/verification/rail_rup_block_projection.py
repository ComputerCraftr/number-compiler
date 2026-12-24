"""Prepare untrusted ordered blocks and a shorter proof from parsed RUP input.

The Isabelle checker proves clause inclusion and checks the shorter proof.
This development helper does not prove trace equivalence or source semantics.
"""

from devtools.verification.rail_rup_import import (
    ImportedRup,
    render_line,
    supported_fixture,
    uses_ordered_blocks,
)
from devtools.verification.rail_rup_import import project as project


def render(data: ImportedRup, seed: int, cut: int) -> str:
    """Render data definitions only; all theorem authority remains in HOL."""
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported fixture")
    name = f"rail_{seed}_{cut}"
    theory = f"Rail_RUP_{seed}_{cut}"
    if not uses_ordered_blocks(seed, cut):
        raise ValueError("fixture has no ordered block session")
    _, lines = project(data)
    proof = ",\n  ".join(map(render_line, lines))
    return (
        f'theory {theory}_Projection\n  imports {theory} "Rail_RUP_Blocks.Rail_RUP_Blocks"\n'
        "begin\n\ntext \\<open>Untrusted projection witness; no source theorem is asserted.\\<close>\n\n"
        f"definition {name}_small_db :: rup_db where\n"
        f'  "{name}_small_db = rup_selected_blocks {name}_blocks"\n\n'
        f'definition {name}_small_proof :: "rup_line list" where\n'
        f'  "{name}_small_proof = [\n  {proof}]"\n\n'
        "ML \\<open>\n"
        f" val checked = @{{thms {name}_blocks_def {name}_small_db_def {name}_small_proof_def}};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )


def render_check(seed: int, cut: int) -> str:
    """Render the common conditional HOL check for one registered fixture."""
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported fixture")
    name = f"rail_{seed}_{cut}"
    theory = f"Rail_RUP_{seed}_{cut}"
    return (
        f"theory {theory}_Blocked\n"
        f"  imports {theory}_Projection\n"
        "begin\n\n"
        "text \\<open>Both databases derive from one ordered list of clause blocks.\n"
        "  The smaller proof is independently checked in the kernel. It is not\n"
        "  asserted in HOL to be a transformation of the original LRAT trace.\\<close>\n\n"
        f"lemma {name}_full_blocks:\n"
        f'  "{name}_db = concat (map snd {name}_blocks)"\n'
        f"  by (rule {name}_db_def)\n\n"
        f"lemma {name}_selected_blocks:\n"
        f'  "{name}_small_db = rup_selected_blocks {name}_blocks"\n'
        f"  by (rule {name}_small_db_def)\n\n"
        f"lemma {name}_small_refutation:\n"
        f'  "rup_refutation {name}_small_db {name}_small_proof"\n'
        f"  unfolding {name}_small_db_def {name}_small_proof_def\n"
        "    rup_flip_def rup_remaining_def\n"
        f"  apply (simp only: {name}_blocks_def rup_selected_blocks.simps append.simps if_True if_False)\n"
        "  by code_simp\n\n"
        f"theorem {name}_full_unsatisfiable:\n"
        f'  "\\<not> rup_model v {name}_db"\n'
        f"  by (rule rup_blocks_unsatisfiable[OF {name}_full_blocks\n"
        f"      {name}_selected_blocks {name}_small_refutation])\n\n"
        "ML \\<open>\n"
        f" val checked = @{{thms {name}_full_blocks {name}_selected_blocks\n"
        f"   {name}_small_refutation {name}_full_unsatisfiable}};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )
