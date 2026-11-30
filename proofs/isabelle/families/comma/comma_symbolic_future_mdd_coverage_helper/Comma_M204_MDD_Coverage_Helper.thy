theory Comma_M204_MDD_Coverage_Helper
  imports Comma_Symbolic_Future_MDD_Vector_Issuer.Comma_M204_MDD_Vector_Issuer
begin

inductive comma_mdd_ids_subseq :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  empty: "comma_mdd_ids_subseq [] ys"
| skip: "comma_mdd_ids_subseq xs ys \<Longrightarrow> comma_mdd_ids_subseq xs (x # ys)"
| matched: "comma_mdd_ids_subseq xs ys \<Longrightarrow> comma_mdd_ids_subseq (x # xs) (x # ys)"

lemma comma_mdd_ids_subseq_sound:
  "comma_mdd_ids_subseq xs ys \<Longrightarrow> set xs \<subseteq> set ys"
  by (induction rule: comma_mdd_ids_subseq.induct) auto

lemma comma_mdd_row_ids_covered:
  assumes "comma_mdd_ids_subseq (map fst rows) labels"
  shows "\<forall>cid. cid \<in> fst ` set rows \<longrightarrow> cid \<in> set labels"
  using comma_mdd_ids_subseq_sound[OF assms] by auto

lemma comma_mdd_child_coverage_dispatch:
  assumes "list_all (\<lambda>child. \<forall>cid. P child cid) children"
    and "child \<in> set children"
  shows "P child cid"
  using assms unfolding list_all_iff by blast

ML_file "coverage_helper.ML"

ML \<open>
  val checked = @{thms comma_mdd_ids_subseq_sound comma_mdd_row_ids_covered
    comma_mdd_child_coverage_dispatch};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "MDD ordered coverage helper" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "MDD ordered coverage helper"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
