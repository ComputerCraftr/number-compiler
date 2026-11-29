theory Comma_Symbolic_Full_Source_Selective_Two
  imports Comma_Symbolic_Full_Source_Selective_Compiler.Comma_Symbolic_Full_Source_Selective_Compiler
    Comma_Symbolic_B32_Grouped_Class_Two.Comma_Symbolic_B32_Grouped_Class_Two
begin

local_setup \<open>Comma_Full_Selective_Seed.publish "Comma_Symbolic_Full_Source_Selective_Two" 2
  @{thm comma_guarded_grouped_seed_2}\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_selective_2};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full class-two source seed"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full class-two seed used oracle or skipped proof";
\<close>
end
