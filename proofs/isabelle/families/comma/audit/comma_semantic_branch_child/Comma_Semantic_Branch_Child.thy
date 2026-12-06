theory Comma_Semantic_Branch_Child
  imports Comma_Semantic_Branch_Source.Comma_Semantic_Branch_Source
begin

text \<open>The source-bound zero successor is a terminating landmine.  Both
its first physical chart and its following decade summary are independently
issued from the same checked chart laws.\<close>

ML_file "branch_child_source.ML"
local_setup \<open>comma_issue_zero_child\<close>

lemma comma_semantic_z4_source_crossing:
  "snd (snd (comma_round_close 12 (Comma_Entry 4 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 30)"
  using comma_zero_child_source_actions(1)
  by (simp only: comma_summary_chart_control_refines)

lemma comma_semantic_z4_source_outcome:
  "comma_semantic_macro_defined (Comma_Z,4,12)"
  "comma_semantic_total_macro (Comma_Z,4,12) = Comma_Landmine_At 2"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 13 30) 1 Comma_Terminal_Landmine"
    using comma_zero_child_source_actions(2) by (simp only: One_nat_def)
  have witness: "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade 13 30) height terminal \<and>
      Comma_Landmine_At 2 = comma_summary_outcome (height+1) terminal"
    apply (rule exI[of _ 1], rule exI[of _ Comma_Terminal_Landmine], rule conjI)
     apply (rule summary)
    by simp
  have semantics: "comma_boundary_summary_semantics (Comma_Z,4,12) (Comma_Landmine_At 2)"
    using comma_semantic_z4_source_crossing witness
    by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
      comma_finite_initial_def comma_boundary_valid_def)
  show "comma_semantic_macro_defined (Comma_Z,4,12)"
    using semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro (Comma_Z,4,12) = Comma_Landmine_At 2"
    by (rule comma_semantic_total_macro_agrees[OF semantics])
qed

theorem comma_semantic_z4_source_terminates:
  "comma_semantic_boundary_terminates (Comma_Z,4,12)"
  by (rule comma_semantic_boundary_terminates.terminal[where d=2])
    (simp_all add: comma_boundary_valid_def comma_semantic_z4_source_outcome)

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued terminating zero successor"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_semantic_z4_source_crossing comma_semantic_z4_source_outcome
      comma_semantic_z4_source_terminates};
\<close>

end
