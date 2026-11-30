theory Comma_Symbolic_Source_Live_Cycle_Batch_004
  imports Comma_Symbolic_Source_Live_Cycle_Batch_000.Comma_Symbolic_Source_Live_Cycle_Batch_000
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_004" 4 24 "comma_source_live_cycle_batch_004"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_004};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_004" "source-cycle"
    "cycle-004-audit" NONE "cycle-dependency-audit" (SOME 4) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 4"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_004" "source-cycle"
    "cycle-004-audit" NONE "cycle-dependency-audit" (SOME 4) "done";
\<close>
end
