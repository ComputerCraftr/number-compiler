theory Comma_Semantic_Branch_Z3
  imports Comma_Semantic_Branch_N3.Comma_Semantic_Branch_N3
begin

text \<open>The original Z3 source reaches its ordered fork and the N2
successor is a landmine.  The Z2 successor remains explicit.\<close>

ML_file "branch_z3_source.ML"
local_setup \<open>comma_issue_z3_branch\<close>

lemma comma_z3_branch_source_rounds:
  "snd (snd (comma_round_close 25 (Comma_Entry 3 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 90)"
  "snd (snd (comma_round_close 29 (Comma_Near 1 0 1))) = Comma_Round_Landmine 0"
  using comma_z3_branch_source_actions(1,3)
  by (simp_all only: comma_summary_chart_control_refines)

lemma comma_z3_branch_source_semantics:
  "comma_boundary_summary_semantics (Comma_Z,3,25) (Comma_Fork_At 2 4)"
  "comma_boundary_summary_semantics (Comma_N,2,29) (Comma_Landmine_At 0)"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 26 90) 3 (Comma_Terminal_Fork 2)"
    using comma_z3_branch_source_actions(2) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 26 90) height terminal \<and>
      Comma_Fork_At 2 4 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 3], rule exI[of _ "Comma_Terminal_Fork 2"], rule conjI)
     apply (rule summary)
    by simp
  show "comma_boundary_summary_semantics (Comma_Z,3,25) (Comma_Fork_At 2 4)"
    using comma_z3_branch_source_rounds(1) witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_boundary_summary_semantics (Comma_N,2,29) (Comma_Landmine_At 0)"
    using comma_z3_branch_source_rounds(2)
    by (simp add: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
qed

theorem comma_semantic_zero_child_from_z2:
  assumes z2: "comma_semantic_boundary_terminates (Comma_Z,2,29)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have n2: "comma_semantic_boundary_terminates (Comma_N,2,29)"
  proof (rule comma_semantic_boundary_terminates.terminal[where d=0])
    show "comma_boundary_valid (Comma_N,2,29)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,2,29)"
      using comma_z3_branch_source_semantics(2) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,2,29) = Comma_Landmine_At 0"
      by (rule comma_semantic_total_macro_agrees[OF comma_z3_branch_source_semantics(2)])
  qed
  have z3: "comma_semantic_boundary_terminates (Comma_Z,3,25)"
  proof (rule comma_semantic_boundary_terminates_fork[where a=2 and d=4])
    show "comma_boundary_valid (Comma_Z,3,25)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_Z,3,25)"
      using comma_z3_branch_source_semantics(1) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_Z,3,25) = Comma_Fork_At 2 4"
      by (rule comma_semantic_total_macro_agrees[OF comma_z3_branch_source_semantics(1)])
    show "comma_semantic_boundary_terminates
      (Comma_N,2,(snd (snd (Comma_Z,3,25))+4) mod 924)"
      using n2 by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,2,(snd (snd (Comma_Z,3,25))+4) mod 924)"
      using z2 by (simp only: prod.sel; simp)
  qed
  show ?thesis by (rule comma_semantic_zero_child_from_z3[OF z3])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued Z3 and N2 outcomes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_z3_branch_source_rounds comma_z3_branch_source_semantics
      comma_semantic_zero_child_from_z2};
\<close>

end
