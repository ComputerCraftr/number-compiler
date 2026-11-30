theory Comma_Symbolic_Source_Live_Cycle_Batch_124
  imports Comma_Symbolic_Source_Live_Cycle_Batch_100.Comma_Symbolic_Source_Live_Cycle_Batch_100
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_124" 124 24 "comma_source_live_cycle_batch_124"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_124};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_124" "source-cycle"
    "cycle-124-audit" NONE "cycle-dependency-audit" (SOME 124) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 124"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_124" "source-cycle"
    "cycle-124-audit" NONE "cycle-dependency-audit" (SOME 124) "done";
\<close>
end
