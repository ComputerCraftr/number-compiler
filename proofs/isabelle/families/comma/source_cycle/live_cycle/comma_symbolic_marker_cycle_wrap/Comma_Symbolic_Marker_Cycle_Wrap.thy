theory Comma_Symbolic_Marker_Cycle_Wrap
  imports Comma_Symbolic_Marker_Trace_Walk.Comma_Symbolic_Marker_Trace_Walk
    Comma_Symbolic_Source_Live_Cycle_Batch_308.Comma_Symbolic_Source_Live_Cycle_Batch_308
begin

text \<open>The wrap trace is one of the checked source cycle receipts; its nine
crossings lead to the phase-10 source fork.\<close>

lemma comma_source_cycle_wrap_point_trace:
  "comma_source_point_trace 1 (Comma_Entry 8 0 0) 9 (Comma_Terminal_Fork 2)"
proof -
  have edge: "comma_point_cycle_step ((Comma_Z,8,1),9,2) ((Comma_N,2,10),2,7)"
    by (rule comma_source_live_cycle_batch_308(6))
  show ?thesis using edge
    by (simp add: comma_point_cycle_step_def Let_def comma_finite_initial_def)
qed

ML \<open>
  val checked = @{thms comma_source_cycle_wrap_point_trace};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Checked source cycle wrap fork"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
