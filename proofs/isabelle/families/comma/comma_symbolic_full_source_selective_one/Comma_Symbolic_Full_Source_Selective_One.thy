theory Comma_Symbolic_Full_Source_Selective_One
  imports Comma_Symbolic_Full_Source_Selective_Two.Comma_Symbolic_Full_Source_Selective_Two
    Comma_Symbolic_Full_Source_Selective_Shard.Comma_Symbolic_Full_Source_Selective_Shard
    Comma_Symbolic_B32_Seed_One.Comma_Symbolic_B32_Seed_One
begin

local_setup \<open>Comma_Full_Selective_Seed.publish "Comma_Symbolic_Full_Source_Selective_One" 1
  @{thm comma_guarded_seed_one}\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_selective_1};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full class-one source seed"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full class-one seed uses oracle or skipped proof";
\<close>
end
