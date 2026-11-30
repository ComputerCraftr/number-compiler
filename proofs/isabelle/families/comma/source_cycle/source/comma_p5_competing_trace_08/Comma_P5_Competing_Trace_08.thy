theory Comma_P5_Competing_Trace_08
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_08"
  "comma_p5_competing_trace_08" [(true, 9, 806, 1, 3), (true, 9, 811, 4, 5), (true, 9, 841, 1, 3), (true, 9, 848, 2, 6), (true, 9, 855, 3, 5), (true, 9, 885, 3, 3), (true, 9, 915, 3, 9), (true, 9, 921, 2, 2), (true, 9, 923, 1, 4), (false, 2, 0, 0, 6), (false, 2, 1, 2, 9), (false, 2, 2, 3, 8)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_08};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 08" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 08"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
