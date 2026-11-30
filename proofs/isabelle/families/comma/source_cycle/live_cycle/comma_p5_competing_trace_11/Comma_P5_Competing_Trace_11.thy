theory Comma_P5_Competing_Trace_11
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_11"
  "comma_p5_competing_trace_11" [(false, 3, 909, 1, 8), (false, 3, 915, 1, 2), (false, 3, 920, 2, 3), (false, 4, 0, 1, 7), (false, 4, 2, 1, 7), (false, 4, 3, 7, 8), (false, 4, 4, 2, 7), (false, 4, 896, 3, 2), (false, 4, 907, 1, 6), (false, 4, 911, 1, 4), (false, 4, 912, 3, 7), (false, 4, 913, 15, 8)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_11};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 11" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 11"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
