theory Comma_P5_Competing_Trace_10
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_10"
  "comma_p5_competing_trace_10" [(false, 2, 915, 5, 2), (false, 2, 916, 1, 2), (false, 2, 918, 0, 6), (false, 2, 923, 0, 9), (false, 3, 1, 6, 6), (false, 3, 4, 4, 5), (false, 3, 807, 4, 9), (false, 3, 822, 6, 7), (false, 3, 835, 1, 5), (false, 3, 877, 13, 3), (false, 3, 888, 6, 7), (false, 3, 896, 2, 8)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_10};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 10" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 10"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
