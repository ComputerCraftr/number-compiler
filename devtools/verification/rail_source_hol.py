"""Render source-derived rail words as untrusted Isabelle data.

The generated theorem checks a CNF/row encoding equality in HOL. Executable
source reconstruction, the digest, and physical orbit refinement remain
separate evidence, not kernel authority.
"""

import hashlib

from devtools.verification.rail_rup_builder import RailFormula
from devtools.verification.rail_rup_import import (
    ImportedRup,
    supported_fixture,
    uses_ordered_blocks,
)
from devtools.verification.rail_source_rows import SourceRows


def render_source(data: SourceRows, imported: ImportedRup) -> str:
    """Render bounded rows only after reconstructing the full pinned miter."""
    seed, cut = data["seed"], data["cut"]
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported fixture")
    if data["cnf_sha256"] != imported.cnf_sha256:
        raise ValueError("source and parsed CNF digests differ")
    words, rows = data["words"], data["rows"]
    if (
        not words
        or words != sorted(words)
        or len({tuple(w) for w in words}) != len(words)
    ):
        raise ValueError("word table must be sorted and injective")
    if any(
        not word or any(type(d) is not int or d < 0 or d > 9 for d in word)
        for word in words
    ):
        raise ValueError("invalid source word")
    if not rows or any(
        len(row) != 2
        or not row[0]
        or any(
            type(index) is not int or index < 0 or index >= len(words)
            for side in row
            for index in side
        )
        or any(side != sorted(set(side)) for side in row)
        for row in rows
    ):
        raise ValueError("invalid or unordered source rows")
    if len(imported.clauses) < 256 or any(
        len(clause) != 1 or clause[0][0] != index
        for index, clause in enumerate(imported.clauses[:256], 1)
    ):
        raise ValueError("invalid source commitment units")
    bits = [clause[0][1] for clause in imported.clauses[:256]]
    formula = RailFormula()
    for bit in bits:
        formula.variables += 1
        literal = formula.variables
        formula.clause(literal if bit else -literal)
    bad, _ = formula.domain(len(rows))
    for index, (source, target) in enumerate(rows):
        selectors, _ = formula.domain(len(source))
        target_ids = set(target)
        for selector, word_id in zip(selectors, source, strict=True):
            if word_id in target_ids:
                formula.clause(-bad[index], -selector)
    text = f"p cnf {formula.variables} {len(formula.clauses)}\n"
    text += "".join(" ".join(map(str, (*row, 0))) + "\n" for row in formula.clauses)
    parsed = f"p cnf {imported.variables} {len(imported.clauses)}\n"
    for clause in imported.clauses:
        literals = (
            variable if positive else -variable for variable, positive in clause
        )
        parsed += " ".join(map(str, (*literals, 0))) + "\n"
    if (
        text != parsed
        or hashlib.sha256(text.encode("ascii")).hexdigest() != imported.cnf_sha256
    ):
        raise ValueError("source rows do not regenerate the pinned CNF")

    name = f"rail_{seed}_{cut}_source"
    theory = f"Rail_RUP_{seed}_{cut}_Source_Data"

    def naturals(values: list[int]) -> str:
        return "[" + ",".join(map(str, values)) + "]"

    word_data = ",\n  ".join(map(naturals, words))
    row_data = ",\n  ".join(f"({naturals(row[0])},{naturals(row[1])})" for row in rows)
    return (
        f'theory {theory}\n  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"\n'
        "begin\n\ntext \\<open>Untrusted finite source witness. The external source\n"
        "  reconstruction is not itself an Isabelle source or orbit theorem.\\<close>\n\n"
        f'definition {name}_words :: "nat list list" where\n'
        f'  "{name}_words = [\n  {word_data}]"\n\n'
        f'definition {name}_rows :: "(nat list \\<times> nat list) list" where\n'
        f'  "{name}_rows = [\n  {row_data}]"\n\n'
        "ML \\<open>\n"
        f" val checked = @{{thms {name}_words_def {name}_rows_def}};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )


_SOURCE_PARENTS = {
    (12, 108): "Rail_RUP_12_108_Blocked",
    (37, 188): "Rail_RUP_37_188_Blocked",
    (97, 157): "Rail_RUP_97_157_Compact",
    (97, 158): "Rail_RUP_97_158_Blocked",
    (196, 152): "Rail_RUP_196_152_Blocked",
}


def render_source_check(seed: int, cut: int) -> str:
    """Render one finite equality and inclusion using checked shared owners."""
    parent = _SOURCE_PARENTS.get((seed, cut))
    if parent is None:
        raise ValueError("unsupported sibling source leaf")
    name = f"rail_{seed}_{cut}"
    blocks = f"{name}_blocks_def " if uses_ordered_blocks(seed, cut) else ""
    src = f"{name}_source"
    theory = f"Rail_RUP_{seed}_{cut}_Source"
    return (
        f"theory {theory}\n"
        f'  imports {theory}_Data "Rail_RUP_Source_Generic.Rail_RUP_Source_Generic"\n'
        f'    "{parent}.{parent}"\n'
        "begin\n\n"
        "text \\<open>This finite source table was extracted by executable code.\n"
        "  The miter equality and inclusion are kernel obligations; no physical\n"
        "  source refinement or hash theorem is asserted here.\\<close>\n\n"
        f'definition {src}_bits :: "bool list" where\n'
        f'  "{src}_bits = map (list_all snd) (takeWhile (\\<lambda>xs. length xs = 1) {name}_db)"\n\n'
        f"lemma {src}_commitment_shape:\n"
        f'  "length (takeWhile (\\<lambda>xs. length xs = 1) {name}_db) = 256 \\<and>\n'
        f'    map (map fst) (takeWhile (\\<lambda>xs. length xs = 1) {name}_db) = map (\\<lambda>i. [i]) [1..<257]"\n'
        f"  unfolding {name}_db_def {blocks}by code_simp\n\n"
        f"lemma {src}_word_table_distinct:\n"
        f'  "distinct {src}_words"\n'
        f"  unfolding {src}_words_def by code_simp\n\n"
        f"lemma {src}_word_id_injective:\n"
        f'  assumes "i < length {src}_words" "j < length {src}_words"\n'
        f'    and "{src}_words ! i = {src}_words ! j"\n'
        '  shows "i = j"\n'
        f"  by (rule rail_word_table_injective[OF {src}_word_table_distinct assms])\n\n"
        f"lemma {src}_indices_valid:\n"
        f'  "list_all (\\<lambda>(src,dst). list_all (\\<lambda>x. x < length {src}_words) src \\<and>\n'
        f'      list_all (\\<lambda>x. x < length {src}_words) dst) {src}_rows"\n'
        f"  unfolding {src}_rows_def {src}_words_def by code_simp\n\n"
        f"lemma {src}_nonempty_list:\n"
        f'  "list_all (\\<lambda>row. fst row \\<noteq> []) {src}_rows"\n'
        f"  unfolding {src}_rows_def by code_simp\n\n"
        f"lemma {src}_miter_eq:\n"
        f'  "{name}_db = rail_nested_miter {src}_bits\n'
        f'    (rail_index_bad {src}_rows) (rail_index_blocks {src}_rows)"\n'
        f"  unfolding {name}_db_def {blocks}{src}_bits_def {src}_rows_def\n"
        "    rail_nested_miter_def rail_commitment_units_def rail_index_bad_def\n"
        "    rail_index_blocks_def rail_index_groups_def rail_row_sizes_def rail_row_base_def\n"
        "    rail_membership_edges_def rup_domain_def rup_forbidden_pairs_def\n"
        "  by code_simp\n\n"
        f"theorem {src}_ids_included:\n"
        f'  "\\<forall>i<length {src}_rows.\n'
        f'    set (fst ({src}_rows ! i)) \\<subseteq> set (snd ({src}_rows ! i))"\n'
        f"  by (rule rail_source_ids_included[OF {src}_nonempty_list {src}_miter_eq])\n"
        f"     (rule {name}_full_unsatisfiable)\n\n"
        f'definition {src}_decoded_rows :: "(nat list list \\<times> nat list list) list" where\n'
        f'  "{src}_decoded_rows = rail_decode_rows ((!) {src}_words) {src}_rows"\n\n'
        f"theorem {src}_words_included:\n"
        f'  "\\<forall>i<length {src}_decoded_rows.\n'
        f'    set (fst ({src}_decoded_rows ! i)) \\<subseteq> set (snd ({src}_decoded_rows ! i))"\n'
        f"  unfolding {src}_decoded_rows_def\n"
        f"  by (rule rail_source_words_included[OF {src}_ids_included])\n\n"
        "ML \\<open>\n"
        f" val checked = @{{thms {src}_bits_def {src}_commitment_shape\n"
        f"   {src}_word_table_distinct {src}_word_id_injective\n"
        f"   {src}_indices_valid {src}_nonempty_list {src}_miter_eq\n"
        f"   {src}_ids_included {src}_words_included}};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )
