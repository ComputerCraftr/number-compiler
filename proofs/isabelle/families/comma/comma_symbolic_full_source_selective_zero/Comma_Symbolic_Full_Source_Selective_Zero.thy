theory Comma_Symbolic_Full_Source_Selective_Zero
  imports Comma_Symbolic_Full_Source_Selective_Compiler.Comma_Symbolic_Full_Source_Selective_Compiler
    Comma_Symbolic_B32_Row.Comma_Symbolic_B32_Row
begin

local_setup \<open>fn lthy =>
  let
    val bad = @{thm comma_source_phase_sym} OF
      [@{thm comma_source_phase_from_eq} OF [@{thm comma_guarded_class_zero_bad_row}]]
  in Comma_Full_Selective_Seed.publish "Comma_Symbolic_Full_Source_Selective_Zero" 0 bad lthy end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_selective_0};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Full source guarded extraction" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full source guarded extraction"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
