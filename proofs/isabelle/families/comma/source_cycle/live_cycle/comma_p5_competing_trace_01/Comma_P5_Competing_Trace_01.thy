theory Comma_P5_Competing_Trace_01
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_01"
  "comma_p5_competing_trace_01" [(true, 2, 920, 3, 7), (true, 2, 921, 0, 8), (true, 2, 922, 4, 3), (true, 3, 1, 0, 5), (true, 3, 2, 5, 2), (true, 3, 3, 2, 9), (true, 3, 4, 0, 5), (true, 3, 804, 2, 9), (true, 3, 819, 1, 8), (true, 3, 842, 2, 4), (true, 3, 847, 0, 5), (true, 3, 886, 0, 5)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_01};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 01" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 01"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
