theory Comma_P5_Competing_Trace_00
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_00"
  "comma_p5_competing_trace_00" [(true, 2, 0, 1, 2), (true, 2, 3, 0, 8), (true, 2, 4, 5, 2), (true, 2, 766, 2, 8), (true, 2, 775, 0, 8), (true, 2, 842, 3, 5), (true, 2, 866, 4, 4), (true, 2, 868, 5, 6), (true, 2, 871, 16, 8), (true, 2, 913, 5, 4), (true, 2, 916, 1, 3), (true, 2, 917, 6, 8)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_00};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 00" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 00"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
