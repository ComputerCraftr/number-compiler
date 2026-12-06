theory Comma_Semantic_Branch_Z2_Tail
  imports Comma_Semantic_Branch_Z3.Comma_Semantic_Branch_Z3
begin

text \<open>A bounded original-source tail supplies an exact ordered landmine
summary for the later Z2 continuation.\<close>

ML_file "branch_z2_tail.ML"
local_setup \<open>comma_issue_z2_tail\<close>

lemma comma_z2_tail_exact_summary:
  "comma_decade_exact_summary (Comma_Decade 35 3) 4 Comma_Terminal_Landmine"
  using comma_z2_source_tail_summary by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued Z2 tail summary"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_z2_tail_exact_summary};
\<close>

end
