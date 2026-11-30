theory Comma_P5_Competing_Trace_12
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_12"
  "comma_p5_competing_trace_12" [(false, 4, 917, 1, 7), (false, 4, 918, 1, 8), (false, 4, 920, 1, 2), (false, 5, 1, 3, 7), (false, 5, 2, 0, 9), (false, 5, 836, 3, 2), (false, 5, 845, 2, 3), (false, 5, 847, 1, 9), (false, 5, 852, 9, 7), (false, 5, 858, 5, 7), (false, 5, 904, 3, 4), (false, 5, 917, 2, 7)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_12};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 12" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 12"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
