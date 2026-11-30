theory Comma_Symbolic_Source_Live_Cycle_Batch_268
  imports Comma_Symbolic_Source_Live_Cycle_Batch_244.Comma_Symbolic_Source_Live_Cycle_Batch_244
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_268" 268 24 "comma_source_live_cycle_batch_268"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_268};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_268" "source-cycle"
    "cycle-268-audit" NONE "cycle-dependency-audit" (SOME 268) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 268"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_268" "source-cycle"
    "cycle-268-audit" NONE "cycle-dependency-audit" (SOME 268) "done";
\<close>
end
