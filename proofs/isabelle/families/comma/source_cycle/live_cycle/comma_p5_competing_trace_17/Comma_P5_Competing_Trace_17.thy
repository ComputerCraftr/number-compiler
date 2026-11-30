theory Comma_P5_Competing_Trace_17
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_17"
  "comma_p5_competing_trace_17" [(false, 9, 911, 3, 2), (false, 9, 913, 2, 3), (false, 9, 918, 2, 3), (false, 9, 922, 9, 9), (false, 9, 923, 4, 6)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_17};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 17" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 17"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
