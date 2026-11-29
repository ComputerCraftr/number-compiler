theory Comma_Symbolic_Sparse_Compact_Disjoint
  imports Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

text \<open>When the two lists have disjoint result labels, the right-hand
list is compacted first by foldr and the left-hand result is appended after
it. The conclusion is literal list equality, including order and guards.\<close>

lemma comma_sparse_insert_labels:
  "set (map snd (comma_sparse_insert cell rows)) = insert (snd cell) (set (map snd rows))"
proof (induction rows)
  case Nil then show ?case by (cases cell) simp
next
  case (Cons entry rows)
  obtain bits out where cell: "cell = (bits,out)" by (cases cell)
  obtain guard result where entry: "entry = (guard,result)" by (cases entry)
  show ?case using Cons.IH by (auto simp: cell entry split: if_splits)
qed

lemma comma_sparse_compact_labels:
  "set (map snd (comma_sparse_compact rows)) = set (map snd rows)"
proof (induction rows)
  case Nil then show ?case by (simp add: comma_sparse_compact_def)
next
  case (Cons cell rows)
  have step: "comma_sparse_compact (cell#rows) = comma_sparse_insert cell (comma_sparse_compact rows)"
    by (simp only: comma_sparse_compact_def foldr_Cons comp_apply)
  show ?case by (simp only: step comma_sparse_insert_labels list.map set_simps Cons.IH)
qed

lemma comma_sparse_insert_after_disjoint_prefix:
  assumes "snd cell \<notin> set (map snd prefix)"
  shows "comma_sparse_insert cell (prefix @ suffix) = prefix @ comma_sparse_insert cell suffix"
  using assms
proof (induction prefix)
  case Nil then show ?case by simp
next
  case (Cons entry prefix)
  obtain bits out where cell: "cell = (bits,out)" by (cases cell)
  obtain guard result where entry: "entry = (guard,result)" by (cases entry)
  show ?case using Cons by (simp add: cell entry)
qed

lemma comma_sparse_fold_after_disjoint_prefix:
  assumes disjoint: "\<And>cell. cell \<in> set rows \<Longrightarrow> snd cell \<notin> set (map snd prefix)"
  shows "foldr comma_sparse_insert rows prefix = prefix @ comma_sparse_compact rows"
  using disjoint
proof (induction rows)
  case Nil then show ?case by (simp add: comma_sparse_compact_def)
next
  case (Cons cell rows)
  have absent: "snd cell \<notin> set (map snd prefix)" using Cons.prems by simp
  have tail: "foldr comma_sparse_insert rows prefix = prefix @ comma_sparse_compact rows"
    by (rule Cons.IH) (use Cons.prems in auto)
  show ?case
    using comma_sparse_insert_after_disjoint_prefix[OF absent, of "comma_sparse_compact rows"] tail
    by (simp add: comma_sparse_compact_def)
qed

theorem comma_sparse_compact_disjoint_append:
  assumes disjoint: "set (map snd bad) \<inter> set (map snd stops) = {}"
  shows "comma_sparse_compact (bad @ stops) =
    comma_sparse_compact stops @ comma_sparse_compact bad"
proof -
  have absent: "snd cell \<notin> set (map snd (comma_sparse_compact stops))"
    if member: "cell \<in> set bad" for cell
  proof
    assume compact_member: "snd cell \<in> set (map snd (comma_sparse_compact stops))"
    have bad_member: "snd cell \<in> set (map snd bad)"
      unfolding set_map by (rule imageI[OF member])
    have stop_member: "snd cell \<in> set (map snd stops)"
      using compact_member by (simp only: comma_sparse_compact_labels)
    have intersection_member: "snd cell \<in> set (map snd bad) \<inter> set (map snd stops)"
      by (rule IntI[OF bad_member stop_member])
    have impossible: "snd cell \<in> {}" using intersection_member[unfolded disjoint] .
    show False by (rule emptyE[OF impossible])
  qed
  show ?thesis
    unfolding comma_sparse_compact_def
    using comma_sparse_fold_after_disjoint_prefix[OF absent]
    by (simp only: foldr_append comma_sparse_compact_def)
qed

lemma comma_sparse_bad_stop_labels_disjoint:
  assumes "list_all (\<lambda>(_,out). comma_guarded_bad out) bad"
    "list_all (\<lambda>(_,out). \<not> comma_guarded_bad out) stops"
  shows "set (map snd bad) \<inter> set (map snd stops) = {}"
  using assms by (auto simp: list_all_iff split: prod.splits)

lemma comma_sparse_compact_disjoint_fixture:
  "comma_sparse_compact
      ([(1,Comma_Guarded_Live 1),(2,Comma_Guarded_Live 1)] @
       [(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]) =
   comma_sparse_compact [(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)] @
   comma_sparse_compact [(1,Comma_Guarded_Live 1),(2,Comma_Guarded_Live 1)]"
  by (rule comma_sparse_compact_disjoint_append) simp

ML \<open>
  val checked = @{thms comma_sparse_insert_labels comma_sparse_compact_labels
    comma_sparse_insert_after_disjoint_prefix comma_sparse_fold_after_disjoint_prefix
    comma_sparse_compact_disjoint_append comma_sparse_bad_stop_labels_disjoint
    comma_sparse_compact_disjoint_fixture};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Disjoint sparse compact reuse"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "disjoint sparse compact reuse uses oracle or skipped proof";
\<close>
end
