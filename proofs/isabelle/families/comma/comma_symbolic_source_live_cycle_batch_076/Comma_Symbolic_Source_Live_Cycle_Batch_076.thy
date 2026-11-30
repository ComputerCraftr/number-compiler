theory Comma_Symbolic_Source_Live_Cycle_Batch_076
  imports Comma_Symbolic_Source_Live_Cycle_Batch_052.Comma_Symbolic_Source_Live_Cycle_Batch_052
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_076" 76 24 "comma_source_live_cycle_batch_076"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_076};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_076" "source-cycle"
    "cycle-076-audit" NONE "cycle-dependency-audit" (SOME 76) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 76"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_076" "source-cycle"
    "cycle-076-audit" NONE "cycle-dependency-audit" (SOME 76) "done";
\<close>
end
