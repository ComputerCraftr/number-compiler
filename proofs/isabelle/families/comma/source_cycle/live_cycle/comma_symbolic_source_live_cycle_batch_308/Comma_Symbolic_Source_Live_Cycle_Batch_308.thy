theory Comma_Symbolic_Source_Live_Cycle_Batch_308
  imports Comma_Symbolic_Source_Live_Cycle_Issuer.Comma_Symbolic_Source_Live_Cycle_Issuer
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_308" 308 6 "comma_source_live_cycle_batch_308"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_308};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_308" "source-cycle"
    "cycle-308-audit" NONE "cycle-dependency-audit" (SOME 308) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 308"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_308" "source-cycle"
    "cycle-308-audit" NONE "cycle-dependency-audit" (SOME 308) "done";
\<close>
end
