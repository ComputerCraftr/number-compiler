theory Comma_Symbolic_Source_Live_Cycle_Batch_000
  imports Comma_Symbolic_Source_Live_Cycle_Issuer.Comma_Symbolic_Source_Live_Cycle_Issuer
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_000" 0 4 "comma_source_live_cycle_batch_000"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_000};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 0"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
