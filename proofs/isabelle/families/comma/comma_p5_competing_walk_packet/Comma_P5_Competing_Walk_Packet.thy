theory Comma_P5_Competing_Walk_Packet
  imports Comma_P5_Competing_Evidence.Comma_P5_Competing_Evidence
begin

text \<open>Each emitted walk is a kernel composition of issued source receipts.
The listed ancestry is only a proposal and supplies no proof authority.\<close>

ML_file "p5_competing_walk_packet.ML"
local_setup \<open>Comma_P5_Competing_Walk_Packet.publish
  @{thms comma_p5_competing_source_evidence}
  @{thms comma_p5_genuine_source_evidence}
  @{thms comma_source_live_cycle_batch_000 comma_source_live_cycle_batch_004 comma_source_live_cycle_batch_028 comma_source_live_cycle_batch_052 comma_source_live_cycle_batch_076 comma_source_live_cycle_batch_100 comma_source_live_cycle_batch_124 comma_source_live_cycle_batch_148 comma_source_live_cycle_batch_172 comma_source_live_cycle_batch_196 comma_source_live_cycle_batch_220 comma_source_live_cycle_batch_244 comma_source_live_cycle_batch_268 comma_source_live_cycle_batch_292 comma_source_live_cycle_batch_308}\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_target_walks comma_p5_competing_cycle_return_walks comma_p5_competing_rejected comma_p5_genuine_competing_packet};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing checked walks" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing checked walks"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
