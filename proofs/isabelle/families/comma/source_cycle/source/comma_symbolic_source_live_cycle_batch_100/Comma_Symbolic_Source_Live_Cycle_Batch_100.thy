theory Comma_Symbolic_Source_Live_Cycle_Batch_100
  imports Comma_Symbolic_Source_Live_Cycle_Batch_076.Comma_Symbolic_Source_Live_Cycle_Batch_076
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_100" 100 24 "comma_source_live_cycle_batch_100"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_100};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_100" "source-cycle"
    "cycle-100-audit" NONE "cycle-dependency-audit" (SOME 100) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 100"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_100" "source-cycle"
    "cycle-100-audit" NONE "cycle-dependency-audit" (SOME 100) "done";
\<close>
end
