theory Comma_Symbolic_B32_Grouped_Class_32
  imports Comma_Symbolic_B32_Grouped_Compiler.Comma_Symbolic_B32_Grouped_Compiler
begin

local_setup \<open>Comma_Grouped_Seed.issue "Comma_Symbolic_B32_Grouped_Class_32" [32]\<close>

ML \<open>
  val checked = @{thms comma_guarded_grouped_seed_32};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Grouped class-32 source seed"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "class-32 seed uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "class-32 seed skips proof" else ();
\<close>
end
