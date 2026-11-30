theory Comma_Symbolic_Source_Live_Cycle_Batch_244
  imports Comma_Symbolic_Source_Live_Cycle_Batch_220.Comma_Symbolic_Source_Live_Cycle_Batch_220
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_244" 244 24 "comma_source_live_cycle_batch_244"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_244};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_244" "source-cycle"
    "cycle-244-audit" NONE "cycle-dependency-audit" (SOME 244) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 244"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_244" "source-cycle"
    "cycle-244-audit" NONE "cycle-dependency-audit" (SOME 244) "done";
\<close>
end
