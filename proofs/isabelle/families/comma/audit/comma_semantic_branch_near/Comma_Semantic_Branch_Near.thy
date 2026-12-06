theory Comma_Semantic_Branch_Near
  imports Comma_Semantic_Branch_Child.Comma_Semantic_Branch_Child
begin

text \<open>The near successor's source actions issue a complete ordered fork.
Termination of both receiving children is an independent obligation.\<close>

ML_file "branch_source_requests.ML"
ML_file "branch_near_source.ML"
local_setup \<open>comma_issue_near_child\<close>

lemma comma_semantic_n4_source_crossing:
  "snd (snd (comma_round_close 12 (Comma_Near 3 0 1))) =
    Comma_Round_Cross (Comma_Entry 1 1 50)"
  using comma_near_child_source_actions(1)
  by (simp only: comma_summary_chart_control_refines)

lemma comma_semantic_n4_source_outcome:
  "comma_semantic_macro_defined (Comma_N,4,12)"
  "comma_semantic_total_macro (Comma_N,4,12) = Comma_Fork_At 3 7"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 13 50) 6 (Comma_Terminal_Fork 3)"
    using comma_near_child_source_actions(2) by (simp only: One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 13 50) height terminal \<and>
      Comma_Fork_At 3 7 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 6], rule exI[of _ "Comma_Terminal_Fork 3"], rule conjI)
     apply (rule summary)
    by simp
  have semantics: "comma_boundary_summary_semantics (Comma_N,4,12) (Comma_Fork_At 3 7)"
    using comma_semantic_n4_source_crossing witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_semantic_macro_defined (Comma_N,4,12)"
    using semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro (Comma_N,4,12) = Comma_Fork_At 3 7"
    by (rule comma_semantic_total_macro_agrees[OF semantics])
qed

lemma comma_semantic_n4_from_receiving_children:
  assumes near: "comma_semantic_boundary_terminates (Comma_N,3,19)"
    and zero: "comma_semantic_boundary_terminates (Comma_Z,3,19)"
  shows "comma_semantic_boundary_terminates (Comma_N,4,12)"
proof (rule comma_semantic_boundary_terminates_fork[where a=3 and d=7])
  show "comma_boundary_valid (Comma_N,4,12)"
    by (simp only: comma_boundary_valid_def prod.sel; simp)
  show "comma_semantic_macro_defined (Comma_N,4,12)"
    by (rule comma_semantic_n4_source_outcome(1))
  show "comma_semantic_total_macro (Comma_N,4,12) = Comma_Fork_At 3 7"
    by (rule comma_semantic_n4_source_outcome(2))
  show "comma_semantic_boundary_terminates
    (Comma_N,3,(snd (snd (Comma_N,4,12))+7) mod 924)"
    using near by (simp only: prod.sel; simp)
  show "comma_semantic_boundary_terminates
    (Comma_Z,3,(snd (snd (Comma_N,4,12))+7) mod 924)"
    using zero by (simp only: prod.sel; simp)
qed

theorem comma_semantic_zero_child_from_receiving_children:
  assumes near: "comma_semantic_boundary_terminates (Comma_N,3,19)"
    and zero: "comma_semantic_boundary_terminates (Comma_Z,3,19)"
  shows "comma_semantic_boundary_terminates (Comma_Z,2,10)"
proof -
  have n4: "comma_semantic_boundary_terminates (Comma_N,4,12)"
    by (rule comma_semantic_n4_from_receiving_children[OF near zero])
  have summary: "comma_decade_exact_summary (Comma_Decade 11 68) 1 (Comma_Terminal_Fork 4)"
    using comma_crt_source_boundary_actions(4) by (simp only: One_nat_def)
  show ?thesis
    by (rule comma_semantic_zero_child_from_source
      [OF comma_semantic_zero_child_source_crossing summary n4 comma_semantic_z4_source_terminates])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued near successor fork"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_semantic_n4_source_crossing comma_semantic_n4_source_outcome
      comma_semantic_n4_from_receiving_children
      comma_semantic_zero_child_from_receiving_children};
\<close>

end
