theory Comma_Symbolic_Full_Source_Selective_Compiler
  imports Comma_Symbolic_Full_Source_Complement.Comma_Symbolic_Full_Source_Complement
    Comma_Symbolic_Boundary_Raw_Compiler.Comma_Symbolic_Boundary_Raw_Compiler
    Comma_Symbolic_B32_Atoms.Comma_Symbolic_B32_Atoms
begin

ML_file "selective_seed.ML"

text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_guard_full_phase comma_guarded_full_round_rows_def};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
