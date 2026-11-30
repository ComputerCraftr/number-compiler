theory Comma_P5_Competing_Trace_02
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_02"
  "comma_p5_competing_trace_02" [(true, 3, 890, 2, 2), (true, 3, 902, 2, 3), (true, 3, 904, 0, 5), (true, 3, 914, 1, 2), (true, 3, 915, 1, 7), (true, 3, 917, 0, 8), (true, 3, 919, 0, 5), (true, 3, 922, 0, 5), (true, 4, 3, 5, 4), (true, 4, 844, 1, 4), (true, 4, 845, 3, 6), (true, 4, 864, 2, 2)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_02};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 02" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 02"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
