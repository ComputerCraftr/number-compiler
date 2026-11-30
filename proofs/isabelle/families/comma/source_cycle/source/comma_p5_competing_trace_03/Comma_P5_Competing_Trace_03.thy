theory Comma_P5_Competing_Trace_03
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_03"
  "comma_p5_competing_trace_03" [(true, 4, 870, 7, 3), (true, 4, 875, 10, 9), (true, 4, 895, 3, 6), (true, 4, 907, 11, 2), (true, 4, 908, 0, 8), (true, 4, 910, 1, 4), (true, 4, 916, 3, 3), (true, 4, 921, 6, 3), (true, 5, 1, 3, 4), (true, 5, 2, 3, 2), (true, 5, 4, 2, 2), (true, 5, 815, 4, 3)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_03};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 03" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 03"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
