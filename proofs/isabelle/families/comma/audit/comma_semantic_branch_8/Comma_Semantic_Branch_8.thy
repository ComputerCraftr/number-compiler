theory Comma_Semantic_Branch_8
  imports Comma_Semantic_Branch_Z5.Comma_Semantic_Branch_Z5
begin

text \<open>The two original-source 8 charts provide an ordered fork and a
landmine.  The 4-branch descendants of that fork remain explicit.\<close>

ML_file "branch_8_source.ML"
local_setup \<open>comma_issue_8_branches\<close>

lemma comma_8_branch_source_rounds:
  "snd (snd (comma_round_close 22 (Comma_Near 7 0 1))) =
    Comma_Round_Cross (Comma_Entry 1 1 13)"
  "snd (snd (comma_round_close 22 (Comma_Entry 8 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 20)"
  using comma_8_branch_source_actions(1,3)
  by (simp_all only: comma_summary_chart_control_refines)

lemma comma_8_branch_source_semantics:
  "comma_boundary_summary_semantics (Comma_N,8,22) (Comma_Fork_At 4 2)"
  "comma_boundary_summary_semantics (Comma_Z,8,22) (Comma_Landmine_At 2)"
proof -
  have ns: "comma_decade_exact_summary (Comma_Decade 23 13) 1 (Comma_Terminal_Fork 4)"
    using comma_8_branch_source_actions(2) by (simp only: One_nat_def)
  have zs: "comma_decade_exact_summary (Comma_Decade 23 20) 1 Comma_Terminal_Landmine"
    using comma_8_branch_source_actions(4) by (simp only: One_nat_def)
  have nw: "\<exists>height terminal. comma_decade_exact_summary (Comma_Decade 23 13) height terminal \<and>
      Comma_Fork_At 4 2 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 1], rule exI[of _ "Comma_Terminal_Fork 4"], rule conjI)
     apply (rule ns)
    by simp
  have zw: "\<exists>height terminal. comma_decade_exact_summary (Comma_Decade 23 20) height terminal \<and>
      Comma_Landmine_At 2 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 1], rule exI[of _ Comma_Terminal_Landmine], rule conjI)
     apply (rule zs)
    by simp
  show "comma_boundary_summary_semantics (Comma_N,8,22) (Comma_Fork_At 4 2)"
    using comma_8_branch_source_rounds(1) nw
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_boundary_summary_semantics (Comma_Z,8,22) (Comma_Landmine_At 2)"
    using comma_8_branch_source_rounds(2) zw
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
qed

theorem comma_semantic_zero_child_from_4_receivers:
  assumes near: "comma_semantic_boundary_terminates (Comma_N,4,24)"
    and zero: "comma_semantic_boundary_terminates (Comma_Z,4,24)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have z8: "comma_semantic_boundary_terminates (Comma_Z,8,22)"
  proof (rule comma_semantic_boundary_terminates.terminal[where d=2])
    show "comma_boundary_valid (Comma_Z,8,22)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_Z,8,22)"
      using comma_8_branch_source_semantics(2) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_Z,8,22) = Comma_Landmine_At 2"
      by (rule comma_semantic_total_macro_agrees[OF comma_8_branch_source_semantics(2)])
  qed
  have n8: "comma_semantic_boundary_terminates (Comma_N,8,22)"
  proof (rule comma_semantic_boundary_terminates_fork[where a=4 and d=2])
    show "comma_boundary_valid (Comma_N,8,22)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,8,22)"
      using comma_8_branch_source_semantics(1) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,8,22) = Comma_Fork_At 4 2"
      by (rule comma_semantic_total_macro_agrees[OF comma_8_branch_source_semantics(1)])
    show "comma_semantic_boundary_terminates
      (Comma_N,4,(snd (snd (Comma_N,8,22))+2) mod 924)"
      using near by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,4,(snd (snd (Comma_N,8,22))+2) mod 924)"
      using zero by (simp only: prod.sel; simp)
  qed
  show ?thesis by (rule comma_semantic_zero_child_from_z5_receivers[OF n8 z8])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued 8-branch outcomes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_8_branch_source_rounds comma_8_branch_source_semantics
      comma_semantic_zero_child_from_4_receivers};
\<close>

end
