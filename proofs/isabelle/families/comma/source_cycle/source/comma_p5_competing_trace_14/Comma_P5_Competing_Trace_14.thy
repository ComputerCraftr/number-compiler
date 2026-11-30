theory Comma_P5_Competing_Trace_14
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_14"
  "comma_p5_competing_trace_14" [(false, 6, 910, 8, 5), (false, 6, 920, 2, 8), (false, 7, 3, 3, 4), (false, 7, 4, 6, 4), (false, 7, 772, 3, 2), (false, 7, 828, 2, 6), (false, 7, 831, 2, 9), (false, 7, 861, 3, 4), (false, 7, 894, 1, 4), (false, 7, 903, 5, 7), (false, 7, 908, 1, 3), (false, 7, 918, 2, 4)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_14};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 14" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 14"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
