"""Prepare untrusted ordered blocks and a shorter proof from parsed RUP input.

The Isabelle checker proves clause inclusion and checks the shorter proof.
This development helper does not prove trace equivalence or source semantics.
"""

from devtools.verification.rail_rup_import import Clause, ImportedRup, Line, Lit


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
        mapped = []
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
    if (seed, cut) != (37, 188):
        raise ValueError("unsupported pilot")
    blocks, lines = project(data)

    def lit(value: Lit) -> str:
        return f"({value[0]},{'True' if value[1] else 'False'})"

    def clause(value: Clause) -> str:
        return "[" + ",".join(map(lit, value)) + "]"

    def db(clauses: list[Clause]) -> str:
        rows = [
            ",".join(map(clause, clauses[i : i + 4])) for i in range(0, len(clauses), 4)
        ]
        return "[" + ",\n    ".join(rows) + "]"

    block_data = ",\n  ".join(
        f"({'True' if keep else 'False'},{db(clauses)})" for keep, clauses in blocks
    )
    compact = [clause for keep, clauses in blocks if keep for clause in clauses]
    proof = ",\n  ".join(
        f"({clause(target)},[{','.join(map(str, hints))}])" for target, hints in lines
    )
    return (
        'theory Rail_RUP_37_188_Projection\n  imports Rail_RUP_37_188 "Rail_RUP_Blocks.Rail_RUP_Blocks"\n'
        "begin\n\ntext \\<open>Untrusted projection witness; no source theorem is asserted.\\<close>\n\n"
        'definition rail_37_188_blocks :: "(bool \\<times> rup_db) list" where\n'
        f'  "rail_37_188_blocks = [\n  {block_data}]"\n\n'
        "definition rail_37_188_small_db :: rup_db where\n"
        f'  "rail_37_188_small_db = {db(compact)}"\n\n'
        'definition rail_37_188_small_proof :: "rup_line list" where\n'
        f'  "rail_37_188_small_proof = [\n  {proof}]"\n\n'
        "ML \\<open>\n"
        " val checked = @{thms rail_37_188_blocks_def rail_37_188_small_db_def rail_37_188_small_proof_def};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )
