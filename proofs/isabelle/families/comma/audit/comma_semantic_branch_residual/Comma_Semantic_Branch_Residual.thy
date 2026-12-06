theory Comma_Semantic_Branch_Residual
  imports Comma_Semantic_Branch_Near.Comma_Semantic_Branch_Near
begin

text \<open>Four checked original-source charts refine the two remaining branch
obligations.  The Z5 crossing still needs its receiving decade summary.\<close>

ML_file "branch_residual_source.ML"
local_setup \<open>comma_issue_branch_residuals\<close>

lemma comma_branch_residual_rounds:
  "snd (snd (comma_round_close 19 (Comma_Near 2 0 1))) = Comma_Round_Fork 5 0"
  "snd (snd (comma_round_close 19 (Comma_Entry 3 0 0))) = Comma_Round_Landmine 0"
  "snd (snd (comma_round_close 19 (Comma_Near 4 0 1))) = Comma_Round_Landmine 0"
  "snd (snd (comma_round_close 19 (Comma_Entry 5 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 15)"
  using comma_branch_residual_source_actions
  by (simp_all only: comma_summary_chart_control_refines)

lemma comma_branch_residual_semantics:
  "comma_boundary_summary_semantics (Comma_N,3,19) (Comma_Fork_At 5 0)"
  "comma_boundary_summary_semantics (Comma_Z,3,19) (Comma_Landmine_At 0)"
  "comma_boundary_summary_semantics (Comma_N,5,19) (Comma_Landmine_At 0)"
  using comma_branch_residual_rounds
  by (simp_all add: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
    comma_finite_initial_def comma_boundary_valid_def)

lemma comma_branch_residual_terminals:
  "comma_semantic_boundary_terminates (Comma_Z,3,19)"
  "comma_semantic_boundary_terminates (Comma_N,5,19)"
proof -
  have valid: "comma_boundary_valid (Comma_Z,3,19)" "comma_boundary_valid (Comma_N,5,19)"
    by (simp_all add: comma_boundary_valid_def)
  have defined: "comma_semantic_macro_defined (Comma_Z,3,19)"
    "comma_semantic_macro_defined (Comma_N,5,19)"
    using comma_branch_residual_semantics by (auto simp: comma_semantic_macro_defined_def)
  have outcome: "comma_semantic_total_macro (Comma_Z,3,19) = Comma_Landmine_At 0"
    "comma_semantic_total_macro (Comma_N,5,19) = Comma_Landmine_At 0"
    by (rule comma_semantic_total_macro_agrees[OF comma_branch_residual_semantics(2)])
       (rule comma_semantic_total_macro_agrees[OF comma_branch_residual_semantics(3)])
  show "comma_semantic_boundary_terminates (Comma_Z,3,19)"
    by (rule comma_semantic_boundary_terminates.terminal[OF valid(1) defined(1) outcome(1)])
  show "comma_semantic_boundary_terminates (Comma_N,5,19)"
    by (rule comma_semantic_boundary_terminates.terminal[OF valid(2) defined(2) outcome(2)])
qed

lemma comma_semantic_zero_child_from_z5:
  assumes z5: "comma_semantic_boundary_terminates (Comma_Z,5,19)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have n3: "comma_semantic_boundary_terminates (Comma_N,3,19)"
  proof (rule comma_semantic_boundary_terminates_fork[where a=5 and d=0])
    show "comma_boundary_valid (Comma_N,3,19)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,3,19)"
      using comma_branch_residual_semantics(1) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,3,19) = Comma_Fork_At 5 0"
      by (rule comma_semantic_total_macro_agrees[OF comma_branch_residual_semantics(1)])
    show "comma_semantic_boundary_terminates
      (Comma_N,5,(snd (snd (Comma_N,3,19))+0) mod 924)"
      using comma_branch_residual_terminals(2) by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,5,(snd (snd (Comma_N,3,19))+0) mod 924)"
      using z5 by (simp only: prod.sel; simp)
  qed
  show ?thesis by (rule comma_semantic_zero_child_from_receiving_children
    [OF n3 comma_branch_residual_terminals(1)])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued residual branch controls"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_branch_residual_rounds comma_branch_residual_semantics
      comma_branch_residual_terminals comma_semantic_zero_child_from_z5};
\<close>

end
