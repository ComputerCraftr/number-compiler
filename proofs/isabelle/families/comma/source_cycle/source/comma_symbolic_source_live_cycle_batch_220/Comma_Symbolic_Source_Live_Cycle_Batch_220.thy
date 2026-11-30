theory Comma_Symbolic_Source_Live_Cycle_Batch_220
  imports Comma_Symbolic_Source_Live_Cycle_Batch_196.Comma_Symbolic_Source_Live_Cycle_Batch_196
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_220" 220 24 "comma_source_live_cycle_batch_220"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_220};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_220" "source-cycle"
    "cycle-220-audit" NONE "cycle-dependency-audit" (SOME 220) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 220"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_220" "source-cycle"
    "cycle-220-audit" NONE "cycle-dependency-audit" (SOME 220) "done";
\<close>
end
