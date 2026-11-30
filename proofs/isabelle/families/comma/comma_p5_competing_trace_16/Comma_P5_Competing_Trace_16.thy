theory Comma_P5_Competing_Trace_16
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_16"
  "comma_p5_competing_trace_16" [(false, 8, 918, 4, 6), (false, 8, 921, 5, 4), (false, 8, 922, 2, 2), (false, 9, 1, 4, 5), (false, 9, 3, 15, 3), (false, 9, 783, 14, 6), (false, 9, 833, 2, 6), (false, 9, 840, 1, 9), (false, 9, 885, 1, 7), (false, 9, 888, 7, 6), (false, 9, 899, 2, 6), (false, 9, 908, 1, 6)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_16};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 16" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 16"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
