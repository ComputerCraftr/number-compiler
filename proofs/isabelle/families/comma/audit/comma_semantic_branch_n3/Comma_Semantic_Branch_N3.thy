theory Comma_Semantic_Branch_N3
  imports Comma_Semantic_Branch_4.Comma_Semantic_Branch_4
begin

text \<open>The admitted N3 source and both of its N5/Z5 successors close from
original-source chart actions.  The independent Z3 branch remains explicit.\<close>

ML_file "branch_n3_source.ML"
local_setup \<open>comma_issue_n3_branch\<close>

lemma comma_n3_source_rounds:
  "snd (snd (comma_round_close 25 (Comma_Near 2 0 1))) = Comma_Round_Fork 5 0"
  "snd (snd (comma_round_close 25 (Comma_Near 4 0 1))) = Comma_Round_Landmine 0"
  "snd (snd (comma_round_close 25 (Comma_Entry 5 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 15)"
  using comma_n3_branch_source_actions(1,2,3)
  by (simp_all only: comma_summary_chart_control_refines)

lemma comma_n3_source_semantics:
  "comma_boundary_summary_semantics (Comma_N,3,25) (Comma_Fork_At 5 0)"
  "comma_boundary_summary_semantics (Comma_N,5,25) (Comma_Landmine_At 0)"
  "comma_boundary_summary_semantics (Comma_Z,5,25) (Comma_Landmine_At 3)"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 26 15) 2 Comma_Terminal_Landmine"
    using comma_n3_branch_source_actions(4) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 26 15) height terminal \<and>
      Comma_Landmine_At 3 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 2], rule exI[of _ Comma_Terminal_Landmine], rule conjI)
     apply (rule summary)
    by simp
  show "comma_boundary_summary_semantics (Comma_N,3,25) (Comma_Fork_At 5 0)"
    using comma_n3_source_rounds(1)
    by (simp add: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_boundary_summary_semantics (Comma_N,5,25) (Comma_Landmine_At 0)"
    using comma_n3_source_rounds(2)
    by (simp add: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_boundary_summary_semantics (Comma_Z,5,25) (Comma_Landmine_At 3)"
    using comma_n3_source_rounds(3) witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
qed

lemma comma_semantic_n3_25_terminates:
  "comma_semantic_boundary_terminates (Comma_N,3,25)"
proof -
  have n5: "comma_semantic_boundary_terminates (Comma_N,5,25)"
  proof (rule comma_semantic_boundary_terminates.terminal[where d=0])
    show "comma_boundary_valid (Comma_N,5,25)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,5,25)"
      using comma_n3_source_semantics(2) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,5,25) = Comma_Landmine_At 0"
      by (rule comma_semantic_total_macro_agrees[OF comma_n3_source_semantics(2)])
  qed
  have z5: "comma_semantic_boundary_terminates (Comma_Z,5,25)"
  proof (rule comma_semantic_boundary_terminates.terminal[where d=3])
    show "comma_boundary_valid (Comma_Z,5,25)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_Z,5,25)"
      using comma_n3_source_semantics(3) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_Z,5,25) = Comma_Landmine_At 3"
      by (rule comma_semantic_total_macro_agrees[OF comma_n3_source_semantics(3)])
  qed
  show ?thesis
  proof (rule comma_semantic_boundary_terminates_fork[where a=5 and d=0])
    show "comma_boundary_valid (Comma_N,3,25)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,3,25)"
      using comma_n3_source_semantics(1) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,3,25) = Comma_Fork_At 5 0"
      by (rule comma_semantic_total_macro_agrees[OF comma_n3_source_semantics(1)])
    show "comma_semantic_boundary_terminates
      (Comma_N,5,(snd (snd (Comma_N,3,25))+0) mod 924)"
      using n5 by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,5,(snd (snd (Comma_N,3,25))+0) mod 924)"
      using z5 by (simp only: prod.sel; simp)
  qed
qed

corollary comma_semantic_zero_child_from_z3:
  assumes "comma_semantic_boundary_terminates (Comma_Z,3,25)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
  by (rule comma_semantic_zero_child_from_3_receivers[OF comma_semantic_n3_25_terminates assms])

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued N3 termination"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_n3_source_rounds comma_n3_source_semantics
      comma_semantic_n3_25_terminates comma_semantic_zero_child_from_z3};
\<close>

end
