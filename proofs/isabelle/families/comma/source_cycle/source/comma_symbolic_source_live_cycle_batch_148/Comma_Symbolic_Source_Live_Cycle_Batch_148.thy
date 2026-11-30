theory Comma_Symbolic_Source_Live_Cycle_Batch_148
  imports Comma_Symbolic_Source_Live_Cycle_Batch_124.Comma_Symbolic_Source_Live_Cycle_Batch_124
begin

local_setup \<open>Comma_Source_Live_Cycle_Issuer.publish
  "Comma_Symbolic_Source_Live_Cycle_Batch_148" 148 24 "comma_source_live_cycle_batch_148"\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_batch_148};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_148" "source-cycle"
    "cycle-148-audit" NONE "cycle-dependency-audit" (SOME 148) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle batch 148"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_Source_Live_Cycle_Batch_148" "source-cycle"
    "cycle-148-audit" NONE "cycle-dependency-audit" (SOME 148) "done";
\<close>
end
