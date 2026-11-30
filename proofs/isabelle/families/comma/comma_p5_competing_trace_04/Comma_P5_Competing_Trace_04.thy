theory Comma_P5_Competing_Trace_04
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_04"
  "comma_p5_competing_trace_04" [(true, 5, 886, 10, 3), (true, 5, 899, 4, 7), (true, 5, 904, 7, 9), (true, 5, 908, 17, 9), (true, 5, 919, 2, 9), (true, 5, 921, 8, 6), (true, 5, 922, 4, 6), (true, 6, 0, 1, 6), (true, 6, 1, 3, 6), (true, 6, 4, 4, 6), (true, 6, 770, 2, 7), (true, 6, 798, 6, 3)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_04};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 04" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 04"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
