theory Comma_P5_Competing_Trace_07
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_07"
  "comma_p5_competing_trace_07" [(true, 8, 884, 2, 3), (true, 8, 894, 11, 8), (true, 8, 898, 12, 4), (true, 8, 901, 3, 2), (true, 8, 908, 1, 2), (true, 8, 911, 2, 9), (true, 8, 917, 13, 8), (true, 8, 919, 2, 4), (true, 8, 923, 5, 3), (true, 9, 0, 2, 2), (true, 9, 2, 1, 2), (true, 9, 782, 1, 9)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_07};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 07" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 07"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
