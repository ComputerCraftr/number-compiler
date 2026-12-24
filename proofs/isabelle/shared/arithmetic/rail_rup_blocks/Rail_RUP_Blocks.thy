theory Rail_RUP_Blocks
  imports "Rail_RUP_Soundness.Rail_RUP_Soundness"
begin

text \<open>Ordered blocks are an untrusted witness. Only the selected blocks
  enter the smaller refutation; equality to the full database is proved in
  the kernel before its unsatisfiability is concluded.\<close>

fun rup_selected_blocks :: "(bool \<times> rup_db) list \<Rightarrow> rup_db" where
  "rup_selected_blocks [] = []"
| "rup_selected_blocks ((keep, clauses) # rest) =
    (if keep then clauses else []) @ rup_selected_blocks rest"

lemma rup_selected_blocks_subset:
  "set (rup_selected_blocks blocks) \<subseteq> set (concat (map snd blocks))"
  by (induction blocks) (auto split: prod.splits if_splits)

theorem rup_blocks_unsatisfiable:
  assumes full: "db = concat (map snd blocks)"
    and selected: "compact_db = rup_selected_blocks blocks"
    and checked: "rup_refutation compact_db proof"
  shows "\<not> rup_model v db"
proof -
  have included: "set compact_db \<subseteq> set db"
    using rup_selected_blocks_subset[of blocks] full selected by simp
  have "\<not> rup_model v compact_db" by (rule rup_refutation_sound[OF checked])
  then show ?thesis using included unfolding rup_model_def by blast
qed

text \<open>Nothing here asserts that the smaller proof is equivalent to the
  original LRAT trace, or that the formula describes an actual rail.\<close>

ML \<open>
 val checked = @{thms rup_selected_blocks_subset rup_blocks_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
