theory Comma_Cycle_Writer_Request_244
  imports Comma_Cycle_Writer_Request_220.Comma_Cycle_Writer_Request_220
    Comma_Symbolic_Source_Live_Cycle_Batch_244.Comma_Symbolic_Source_Live_Cycle_Batch_244
begin

local_setup \<open>Comma_Cycle_Request_Batch.publish "Comma_Cycle_Writer_Request_244" 244
  @{thms comma_source_live_cycle_batch_244}
  "comma_cycle_writer_requests_batch_244"\<close>

ML \<open>
  val checked = @{thms comma_cycle_writer_requests_batch_244};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer request batch 244"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
