theory Comma_Semantic_Branch_Z5
  imports Comma_Semantic_Branch_Residual.Comma_Semantic_Branch_Residual
begin

text \<open>The original-source Z5 crossing and its exact ordered decade
summary issue a fork.  Its two receiving branch obligations remain explicit.\<close>

ML_file "branch_z5_summary.ML"
local_setup \<open>comma_issue_z5_summary\<close>

lemma comma_z5_source_outcome:
  "comma_semantic_macro_defined (Comma_Z,5,19)"
  "comma_semantic_total_macro (Comma_Z,5,19) = Comma_Fork_At 8 3"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 20 15) 2 (Comma_Terminal_Fork 8)"
    using comma_z5_source_summary by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 20 15) height terminal \<and>
      Comma_Fork_At 8 3 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 2], rule exI[of _ "Comma_Terminal_Fork 8"], rule conjI)
     apply (rule summary)
    by simp
  have semantics: "comma_boundary_summary_semantics (Comma_Z,5,19) (Comma_Fork_At 8 3)"
    using comma_branch_residual_rounds(4) witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_semantic_macro_defined (Comma_Z,5,19)"
    using semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro (Comma_Z,5,19) = Comma_Fork_At 8 3"
    by (rule comma_semantic_total_macro_agrees[OF semantics])
qed

theorem comma_semantic_zero_child_from_z5_receivers:
  assumes near: "comma_semantic_boundary_terminates (Comma_N,8,22)"
    and zero: "comma_semantic_boundary_terminates (Comma_Z,8,22)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have z5: "comma_semantic_boundary_terminates (Comma_Z,5,19)"
  proof (rule comma_semantic_boundary_terminates_fork[where a=8 and d=3])
    show "comma_boundary_valid (Comma_Z,5,19)" by (simp add: comma_boundary_valid_def)
    show "comma_semantic_macro_defined (Comma_Z,5,19)" by (rule comma_z5_source_outcome(1))
    show "comma_semantic_total_macro (Comma_Z,5,19) = Comma_Fork_At 8 3"
      by (rule comma_z5_source_outcome(2))
    show "comma_semantic_boundary_terminates
      (Comma_N,8,(snd (snd (Comma_Z,5,19))+3) mod 924)"
      using near by (simp only: prod.sel; simp)
    show "comma_semantic_boundary_terminates
      (Comma_Z,8,(snd (snd (Comma_Z,5,19))+3) mod 924)"
      using zero by (simp only: prod.sel; simp)
  qed
  show ?thesis by (rule comma_semantic_zero_child_from_z5[OF z5])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued Z5 ordered fork"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_z5_source_outcome comma_semantic_zero_child_from_z5_receivers};
\<close>

end
