theory Comma_M204_MDD_Root_Issuer_Core
  imports Comma_Symbolic_Future_MDD_Mask_Sparse_Issuer.Comma_M204_MDD_Mask_Sparse_Issuer
begin

text \<open>Load the exact request-keyed issuer without computing a root. A
registered parent-heap chain can checkpoint completed child nodes separately.\<close>

lemma comma_mdd_child_receipts_dispatch:
  assumes "list_all (\<lambda>child. \<forall>cid phase. P child cid phase) children"
    and "child \<in> set children"
  shows "P child cid phase"
  using assms unfolding list_all_iff by blast

ML_file "root_issuer.ML"

text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_m204_candidate_table_indexed_wellformed comma_mdd_sparse_parent_exact
    comma_mdd_child_receipts_dispatch};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
