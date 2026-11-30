theory Comma_P5_Competing_Trace_06
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_06"
  "comma_p5_competing_trace_06" [(true, 7, 4, 2, 5), (true, 7, 863, 2, 8), (true, 7, 886, 1, 6), (true, 7, 915, 1, 4), (true, 7, 916, 1, 5), (true, 7, 918, 7, 3), (true, 7, 921, 12, 5), (true, 7, 923, 1, 9), (true, 8, 0, 6, 9), (true, 8, 3, 14, 2), (true, 8, 820, 2, 3), (true, 8, 835, 2, 6)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_06};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 06" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 06"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
