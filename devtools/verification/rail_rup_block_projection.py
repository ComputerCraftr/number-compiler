"""Prepare untrusted ordered blocks and a shorter proof from parsed RUP input.

The Isabelle checker proves clause inclusion and checks the shorter proof.
This development helper does not prove trace equivalence or source semantics.
"""

from devtools.verification.rail_rup_import import (
    Clause,
    ImportedRup,
    Line,
    render_clause,
    render_line,
    supported_fixture,
)


def project(data: ImportedRup) -> tuple[list[tuple[bool, list[Clause]]], list[Line]]:
    """Select exactly the used initial clauses and reindex every hint."""
    count = len(data.clauses)
    used = sorted({h for _, hs in data.lines for h in hs if 0 < h <= count})
    positions = {old: new for new, old in enumerate(used, 1)}
    blocks: list[tuple[bool, list[Clause]]] = []
    for index, clause in enumerate(data.clauses, 1):
        keep = index in positions
        if not blocks or blocks[-1][0] != keep:
            blocks.append((keep, []))
        blocks[-1][1].append(clause)
    lines: list[Line] = []
    for prior, (target, hints) in enumerate(data.lines):
        mapped: list[int] = []
        for hint in hints:
            if hint in positions:
                mapped.append(positions[hint])
            elif count < hint <= count + prior:
                mapped.append(len(used) + hint - count)
            else:
                raise ValueError("unmapped or forward proof hint")
        lines.append((target, tuple(mapped)))
    return blocks, lines


def render(data: ImportedRup, seed: int, cut: int) -> str:
    """Render data definitions only; all theorem authority remains in HOL."""
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported fixture")
    name = f"rail_{seed}_{cut}"
    theory = f"Rail_RUP_{seed}_{cut}"
    blocks, lines = project(data)

    def db(clauses: list[Clause]) -> str:
        rows = [
            ",".join(map(render_clause, clauses[i : i + 4]))
            for i in range(0, len(clauses), 4)
        ]
        return "[" + ",\n    ".join(rows) + "]"

    block_data = ",\n  ".join(
        f"({'True' if keep else 'False'},{db(clauses)})" for keep, clauses in blocks
    )
    compact = [clause for keep, clauses in blocks if keep for clause in clauses]
    proof = ",\n  ".join(map(render_line, lines))
    return (
        f'theory {theory}_Projection\n  imports {theory} "Rail_RUP_Blocks.Rail_RUP_Blocks"\n'
        "begin\n\ntext \\<open>Untrusted projection witness; no source theorem is asserted.\\<close>\n\n"
        f'definition {name}_blocks :: "(bool \\<times> rup_db) list" where\n'
        f'  "{name}_blocks = [\n  {block_data}]"\n\n'
        f"definition {name}_small_db :: rup_db where\n"
        f'  "{name}_small_db = {db(compact)}"\n\n'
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
        "text \\<open>The equations compare the complete imported database with the\n"
        "  ordered block witness, and the selected blocks with the smaller database.\n"
        "  The smaller proof is independently checked in the kernel. It is not\n"
        "  asserted in HOL to be a transformation of the original LRAT trace.\\<close>\n\n"
        f"lemma {name}_full_blocks:\n"
        f'  "{name}_db = concat (map snd {name}_blocks)"\n'
        f"  unfolding {name}_db_def {name}_blocks_def by simp\n\n"
        f"lemma {name}_selected_blocks:\n"
        f'  "{name}_small_db = rup_selected_blocks {name}_blocks"\n'
        f"  unfolding {name}_small_db_def {name}_blocks_def by simp\n\n"
        f"lemma {name}_small_refutation:\n"
        f'  "rup_refutation {name}_small_db {name}_small_proof"\n'
        f"  unfolding {name}_small_db_def {name}_small_proof_def\n"
        "    rup_flip_def rup_remaining_def\n"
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
