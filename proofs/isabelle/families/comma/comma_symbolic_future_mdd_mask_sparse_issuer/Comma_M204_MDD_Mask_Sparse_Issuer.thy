theory Comma_M204_MDD_Mask_Sparse_Issuer
  imports Comma_Symbolic_Future_MDD_Mask_Sparse_Parent.Comma_M204_MDD_Mask_Sparse_Parent
begin

fun comma_mdd_child_rows_lookup :: "(nat \<times> (nat \<times> nat) list) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "comma_mdd_child_rows_lookup [] child = []"
| "comma_mdd_child_rows_lookup ((key,rows)#rest) child =
    (if child = key then rows else comma_mdd_child_rows_lookup rest child)"

text \<open>The ML issuer consumes closed sparse child rows and returns a kernel
equality for the exact parent expression. That equality alone is not a source
or Future certificate: apply the separate sparse-parent theorem to authenticated
child semantics and the actual MDD branch before using it.\<close>

ML_file "sparse_parent_issuer.ML"

ML \<open>
  val ctxt = @{context};
  val issuer = Comma_MDD_Sparse_Parent_Issuer.make ctxt;
  val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192};
  val full = Thm.term_of (Thm.rhs_of (#guard guards 1 0 0));
  val children = [0,5,1,78,11,1,1,1,304,1,1];
  val labels = [0,1,5,11,78,304];
  val rows = map (fn cid => (cid, [(cid,full)])) labels;
  val receipt = #issue issuer {period=11,children=children,labels=labels,child_rows=rows};
  val expected = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
      Simplifier.add_simp @{thm comma_m204_branch_4716_literal_masks_def})
      (Thm.cterm_of ctxt @{term comma_m204_branch_4716_literal_masks});
  val _ = if Thm.term_of (Thm.rhs_of receipt) aconv Thm.term_of (Thm.rhs_of expected)
    then () else error "Sparse parent smoke differs from authenticated branch 4716 masks";
  val _ = if null (Thm.hyps_of receipt) andalso Thm.nprems_of receipt = 0 andalso
      null (Thm.tpairs_of receipt) andalso null (Thm_Deps.all_oracles [receipt]) andalso
      not (Thm_Deps.has_skip_proof [receipt]) then () else error "Sparse parent smoke is not kernel-clean";
\<close>

text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_m204_branch_4716_literal_masks_def};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
