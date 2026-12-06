theory Comma_Semantic_Branch_Z2
  imports Comma_Semantic_Branch_Z2_Tail.Comma_Semantic_Branch_Z2_Tail
begin

text \<open>A source-issued Z2 action and the checked tail close the bounded
zero-child branch.  The proof applies for every admitted physical exponent.\<close>

ML_file "branch_z2_source.ML"
local_setup \<open>comma_issue_z2_source\<close>

lemma comma_z2_source_crossing:
  "snd (snd (comma_round_close 29 (Comma_Entry 2 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 80)"
  using comma_z2_source_actions(1)
  by (simp only: comma_summary_chart_control_refines)

lemma comma_z2_source_semantics:
  "comma_boundary_summary_semantics (Comma_Z,2,29) (Comma_Landmine_At 10)"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 30 80) 9 Comma_Terminal_Landmine"
    using comma_z2_source_actions(2) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 30 80) height terminal \<and>
      Comma_Landmine_At 10 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 9], rule exI[of _ Comma_Terminal_Landmine], rule conjI)
     apply (rule summary)
    by simp
  show ?thesis using comma_z2_source_crossing witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
qed

lemma comma_semantic_z2_29_terminates:
  "comma_semantic_boundary_terminates (Comma_Z,2,29)"
proof (rule comma_semantic_boundary_terminates.terminal[where d=10])
  show "comma_boundary_valid (Comma_Z,2,29)" by (simp add: comma_boundary_valid_def)
  show "comma_semantic_macro_defined (Comma_Z,2,29)"
    using comma_z2_source_semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro (Comma_Z,2,29) = Comma_Landmine_At 10"
    by (rule comma_semantic_total_macro_agrees[OF comma_z2_source_semantics])
qed

theorem comma_semantic_zero_child_source_terminates:
  "comma_semantic_boundary_terminates (Comma_Z,2,10)"
  by (rule comma_semantic_zero_child_from_z2[OF comma_semantic_z2_29_terminates])

corollary comma_semantic_zero_child_no_infinite_literal_path:
  assumes "5\<le>p" "p mod 924=10"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value
    (Comma_Z,2,10) p \<and> (\<forall>j. comma_child (path j) (path (Suc j))))"
  by (rule comma_semantic_boundary_terminates_literal[OF comma_semantic_zero_child_source_terminates])
    (use assms in simp_all)

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued zero-child termination"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_z2_source_crossing comma_z2_source_semantics
      comma_semantic_z2_29_terminates comma_semantic_zero_child_source_terminates
      comma_semantic_zero_child_no_infinite_literal_path};
\<close>

end
