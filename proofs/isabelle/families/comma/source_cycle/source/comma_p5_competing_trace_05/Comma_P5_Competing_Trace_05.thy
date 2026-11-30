theory Comma_P5_Competing_Trace_05
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_05"
  "comma_p5_competing_trace_05" [(true, 6, 837, 3, 9), (true, 6, 848, 4, 5), (true, 6, 895, 1, 4), (true, 6, 898, 1, 5), (true, 6, 901, 1, 6), (true, 6, 908, 2, 6), (true, 6, 910, 8, 8), (true, 6, 918, 3, 5), (true, 6, 920, 1, 7), (true, 6, 922, 1, 6), (true, 6, 923, 3, 5), (true, 7, 1, 2, 4)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_05};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 05" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 05"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
