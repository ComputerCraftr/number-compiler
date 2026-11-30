theory Comma_P5_Competing_Trace_13
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_13"
  "comma_p5_competing_trace_13" [(false, 5, 918, 4, 9), (false, 6, 2, 3, 7), (false, 6, 3, 1, 2), (false, 6, 797, 1, 2), (false, 6, 830, 1, 7), (false, 6, 835, 0, 8), (false, 6, 850, 0, 8), (false, 6, 873, 2, 4), (false, 6, 887, 1, 9), (false, 6, 901, 0, 8), (false, 6, 902, 0, 8), (false, 6, 909, 4, 2)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_13};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 13" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 13"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
