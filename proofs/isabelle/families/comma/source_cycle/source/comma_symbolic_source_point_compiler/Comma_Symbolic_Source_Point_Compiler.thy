theory Comma_Symbolic_Source_Point_Compiler
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
    Comma_Symbolic_Boundary_Round_Guards.Comma_Symbolic_Boundary_Round_Guards
    Comma_Symbolic_Near_Source.Comma_Source_Class_Iteration
begin

lemma comma_point_boundary_program_exact:
  assumes valid: "comma_boundary_valid q"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
  shows "comma_semantic_phase_program_round (snd (snd q)) program 0 =
    comma_decisive_endpoint_round (snd (snd q)) (comma_finite_initial q)"
proof -
  obtain guarded where canonical: "comma_canonical_position_admitted (comma_finite_initial q)"
    and base: "comma_finite_initial q = comma_source_continuation_base (comma_finite_initial q)"
    using comma_boundary_source_program[OF valid] by blast
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have unshifted: "comma_shift_position 0 (comma_finite_initial q) = comma_finite_initial q"
    by (cases "comma_finite_initial q") simp_all
  show ?thesis
    using comma_semantic_phase_program_round_exact[OF canonical admitted base binding,
      of "snd (snd q)" 0] by (simp only: unshifted)
qed

lemma comma_point_entry_program_exact:
  assumes offset: "x \<le> 90"
    and binding: "comma_semantic_port_program_of_source (Comma_Entry 1 0 x) = Some program"
  shows "comma_semantic_phase_program_round phase program 0 =
    comma_decisive_endpoint_round phase (Comma_Entry 1 0 x)"
proof -
  have canonical: "comma_canonical_position_admitted (Comma_Entry 1 0 x)"
    using offset by (simp add: comma_canonical_position_admitted_def comma_sector_entry_bound_def)
  have admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  have base: "Comma_Entry 1 0 x = comma_source_continuation_base (Comma_Entry 1 0 x)" by simp
  have unshifted: "comma_shift_position 0 (Comma_Entry 1 0 x) = Comma_Entry 1 0 x" by simp
  show ?thesis
    using comma_semantic_phase_program_round_exact[OF canonical admitted base binding, of phase 0]
    by (simp only: unshifted)
qed

ML_file "point_round.ML"

ML \<open>
  val checked = @{thms comma_point_boundary_program_exact comma_point_entry_program_exact comma_semantic_phase_program_round_unfold};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source point compiler"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
