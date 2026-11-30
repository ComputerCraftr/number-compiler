theory Comma_Cycle_Writer_Request_Batch
  imports Comma_Cycle_Writer_Request_Literal.Comma_Cycle_Writer_Request_Literal
    Comma_Symbolic_Source_Live_Cycle_Batch_000.Comma_Symbolic_Source_Live_Cycle_Batch_000
begin

ML_file "cycle_control_issuer.ML"
ML_file "cycle_request_batch.ML"

local_setup \<open>Comma_Cycle_Request_Batch.publish "Comma_Cycle_Writer_Request_Batch" 0
  @{thms comma_source_live_cycle_batch_000} "comma_cycle_writer_requests_batch_000"\<close>

ML \<open>
  val checked = @{thms comma_cycle_writer_requests_batch_000};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer request batch"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
