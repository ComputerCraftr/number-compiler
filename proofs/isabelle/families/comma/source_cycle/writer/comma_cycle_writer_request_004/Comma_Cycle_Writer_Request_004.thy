theory Comma_Cycle_Writer_Request_004
  imports Comma_Cycle_Writer_Request_Batch.Comma_Cycle_Writer_Request_Batch
    Comma_Symbolic_Source_Live_Cycle_Batch_004.Comma_Symbolic_Source_Live_Cycle_Batch_004
begin

local_setup \<open>Comma_Cycle_Request_Batch.publish "Comma_Cycle_Writer_Request_004" 4
  @{thms comma_source_live_cycle_batch_004}
  "comma_cycle_writer_requests_batch_004"\<close>

ML \<open>
  val checked = @{thms comma_cycle_writer_requests_batch_004};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer request batch 004"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
