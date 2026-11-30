theory Comma_Symbolic_Source_Live_Cycle_Batch_028
  imports Comma_Symbolic_Source_Live_Cycle_Batch_004.Comma_Symbolic_Source_Live_Cycle_Batch_004
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_028" 28 24 "comma_source_live_cycle_batch_028"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_028};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_028" "source-cycle"
    "cycle-028-audit" NONE "cycle-dependency-audit" (SOME 28) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 28"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_028" "source-cycle"
    "cycle-028-audit" NONE "cycle-dependency-audit" (SOME 28) "done";
\<close>
end
