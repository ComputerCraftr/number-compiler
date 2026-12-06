theory Comma_Semantic_Branch_4
  imports Comma_Semantic_Branch_8.Comma_Semantic_Branch_8
begin

text \<open>The original-source 4 charts issue a landmine and an ordered fork.
Termination of both 3-branch descendants remains a separate obligation.\<close>

ML_file "branch_4_source.ML"
local_setup \<open>comma_issue_4_branches\<close>

lemma comma_4_branch_source_rounds:
  "snd (snd (comma_round_close 24 (Comma_Near 3 0 1))) =
    Comma_Round_Cross (Comma_Entry 1 1 50)"
  "snd (snd (comma_round_close 24 (Comma_Entry 4 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 30)"
  using comma_4_branch_source_actions(1,3)
  by (simp_all only: comma_summary_chart_control_refines)

lemma comma_4_branch_source_semantics:
  "comma_boundary_summary_semantics (Comma_N,4,24) (Comma_Landmine_At 3)"
  "comma_boundary_summary_semantics (Comma_Z,4,24) (Comma_Fork_At 3 1)"
proof -
  have ns: "comma_decade_exact_summary (Comma_Decade 25 50) 2 Comma_Terminal_Landmine"
    using comma_4_branch_source_actions(2) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have zs: "comma_decade_exact_summary (Comma_Decade 25 30) 0 (Comma_Terminal_Fork 3)"
    using comma_4_branch_source_actions(4) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have nw: "\<exists>height terminal. comma_decade_exact_summary (Comma_Decade 25 50) height terminal \<and>
      Comma_Landmine_At 3 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 2], rule exI[of _ Comma_Terminal_Landmine], rule conjI)
     apply (rule ns)
    by simp
  have zw: "\<exists>height terminal. comma_decade_exact_summary (Comma_Decade 25 30) height terminal \<and>
      Comma_Fork_At 3 1 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 0], rule exI[of _ "Comma_Terminal_Fork 3"], rule conjI)
     apply (rule zs)
    by simp
  show "comma_boundary_summary_semantics (Comma_N,4,24) (Comma_Landmine_At 3)"
    using comma_4_branch_source_rounds(1) nw
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_boundary_summary_semantics (Comma_Z,4,24) (Comma_Fork_At 3 1)"
    using comma_4_branch_source_rounds(2) zw
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
qed

theorem comma_semantic_zero_child_from_3_receivers:
  assumes near: "comma_semantic_boundary_terminates (Comma_N,3,25)"
    and zero: "comma_semantic_boundary_terminates (Comma_Z,3,25)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have n4: "comma_semantic_boundary_terminates (Comma_N,4,24)"
  proof (rule comma_semantic_boundary_terminates.terminal[where d=3])
    show "comma_boundary_valid (Comma_N,4,24)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_N,4,24)"
      using comma_4_branch_source_semantics(1) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_N,4,24) = Comma_Landmine_At 3"
      by (rule comma_semantic_total_macro_agrees[OF comma_4_branch_source_semantics(1)])
  qed
  have z4: "comma_semantic_boundary_terminates (Comma_Z,4,24)"
  proof (rule comma_semantic_boundary_terminates_fork[where a=3 and d=1])
    show "comma_boundary_valid (Comma_Z,4,24)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_Z,4,24)"
      using comma_4_branch_source_semantics(2) by (auto simp: comma_semantic_macro_defined_def)
    show "comma_semantic_total_macro (Comma_Z,4,24) = Comma_Fork_At 3 1"
      by (rule comma_semantic_total_macro_agrees[OF comma_4_branch_source_semantics(2)])
    show "comma_semantic_boundary_terminates
      (Comma_N,3,(snd (snd (Comma_Z,4,24))+1) mod 924)"
      using near by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,3,(snd (snd (Comma_Z,4,24))+1) mod 924)"
      using zero by (simp only: prod.sel; simp)
  qed
  show ?thesis by (rule comma_semantic_zero_child_from_4_receivers[OF n4 z4])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued 4-branch outcomes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_4_branch_source_rounds comma_4_branch_source_semantics
      comma_semantic_zero_child_from_3_receivers};
\<close>

end
