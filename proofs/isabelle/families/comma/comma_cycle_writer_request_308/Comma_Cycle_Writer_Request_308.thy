theory Comma_Cycle_Writer_Request_308
  imports Comma_Cycle_Writer_Request_292.Comma_Cycle_Writer_Request_292
    Comma_Symbolic_Source_Live_Cycle_Batch_308.Comma_Symbolic_Source_Live_Cycle_Batch_308
begin

local_setup \<open>Comma_Cycle_Request_Batch.publish "Comma_Cycle_Writer_Request_308" 308
  @{thms comma_source_live_cycle_batch_308}
  "comma_cycle_writer_requests_batch_308"\<close>

ML \<open>
  val checked = @{thms comma_cycle_writer_requests_batch_308};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer request batch 308"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
