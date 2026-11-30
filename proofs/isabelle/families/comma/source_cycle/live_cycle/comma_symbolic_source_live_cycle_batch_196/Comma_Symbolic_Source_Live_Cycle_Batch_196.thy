theory Comma_Symbolic_Source_Live_Cycle_Batch_196
  imports Comma_Symbolic_Source_Live_Cycle_Batch_172.Comma_Symbolic_Source_Live_Cycle_Batch_172
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_196" 196 24 "comma_source_live_cycle_batch_196"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_196};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_196" "source-cycle"
    "cycle-196-audit" NONE "cycle-dependency-audit" (SOME 196) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 196"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_196" "source-cycle"
    "cycle-196-audit" NONE "cycle-dependency-audit" (SOME 196) "done";
\<close>
end
