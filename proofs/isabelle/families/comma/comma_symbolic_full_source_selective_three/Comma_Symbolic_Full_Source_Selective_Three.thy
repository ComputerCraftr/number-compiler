theory Comma_Symbolic_Full_Source_Selective_Three
  imports Comma_Symbolic_Full_Source_Selective_One.Comma_Symbolic_Full_Source_Selective_One
    Comma_Symbolic_B32_Grouped_Class_Three.Comma_Symbolic_B32_Grouped_Class_Three
begin

local_setup \<open>Comma_Full_Selective_Shard.publish "Comma_Symbolic_Full_Source_Selective_Three" 3\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_selective_3};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full class-three source seed"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full class-three seed uses oracle or skipped proof";
\<close>
end
