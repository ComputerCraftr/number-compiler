theory Comma_Semantic_Branch_Source
  imports Comma_Semantic_Branch_Induction.Comma_Semantic_Branch_Induction
    Comma_CRT_Guarded_Verifier.Comma_CRT_Guarded_Verifier
begin

text \<open>The original-source chart action fixes the zero child's first
crossing and its exact ordered decade summary.  This proves the fork, while
termination of its two successor branches remains a separate obligation.\<close>

lemma comma_semantic_zero_child_source_crossing:
  "snd (snd (comma_round_close 10 (Comma_Entry 2 0 0))) =
    Comma_Round_Cross (Comma_Entry 1 1 68)"
  using comma_crt_source_boundary_actions(1)
  by (simp only: comma_summary_chart_control_refines)

theorem comma_semantic_zero_child_source_fork:
  "comma_semantic_macro_defined (Comma_Z,2,10)"
  "comma_semantic_total_macro (Comma_Z,2,10) = Comma_Fork_At 4 2"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade 11 68) 1 (Comma_Terminal_Fork 4)"
    using comma_crt_source_boundary_actions(4) by (simp only: One_nat_def)
  show "comma_semantic_macro_defined (Comma_Z,2,10)"
    by (rule comma_semantic_zero_child_fork_from_source(1)
      [OF comma_semantic_zero_child_source_crossing summary])
  show "comma_semantic_total_macro (Comma_Z,2,10) = Comma_Fork_At 4 2"
    by (rule comma_semantic_zero_child_fork_from_source(2)
      [OF comma_semantic_zero_child_source_crossing summary])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued semantic zero-child fork"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_semantic_zero_child_source_crossing comma_semantic_zero_child_source_fork};
\<close>

end
