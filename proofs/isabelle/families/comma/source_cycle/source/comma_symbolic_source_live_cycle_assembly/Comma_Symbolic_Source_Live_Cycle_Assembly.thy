theory Comma_Symbolic_Source_Live_Cycle_Assembly
  imports Comma_Symbolic_Source_Live_Cycle_Batch_292.Comma_Symbolic_Source_Live_Cycle_Batch_292
    Comma_Symbolic_Source_Live_Cycle_Batch_308.Comma_Symbolic_Source_Live_Cycle_Batch_308
begin

ML_file "cycle_assembly.ML"

local_setup \<open>Comma_Source_Live_Cycle_Assembly.publish
  @{thms comma_source_live_cycle_batch_000 comma_source_live_cycle_batch_004 comma_source_live_cycle_batch_028
    comma_source_live_cycle_batch_052 comma_source_live_cycle_batch_076 comma_source_live_cycle_batch_100
    comma_source_live_cycle_batch_124 comma_source_live_cycle_batch_148 comma_source_live_cycle_batch_172
    comma_source_live_cycle_batch_196 comma_source_live_cycle_batch_220 comma_source_live_cycle_batch_244
    comma_source_live_cycle_batch_268 comma_source_live_cycle_batch_292 comma_source_live_cycle_batch_308}\<close>

ML \<open>
  val checked = @{thms comma_source_live_cycle_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source cycle adjacency assembly"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
