theory Comma_P5_Competing_Trace_15
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_15"
  "comma_p5_competing_trace_15" [(false, 7, 919, 3, 2), (false, 8, 3, 2, 4), (false, 8, 4, 7, 7), (false, 8, 768, 2, 6), (false, 8, 775, 7, 2), (false, 8, 850, 5, 9), (false, 8, 865, 3, 2), (false, 8, 887, 12, 9), (false, 8, 902, 11, 4), (false, 8, 905, 6, 8), (false, 8, 906, 2, 4), (false, 8, 910, 7, 4)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_15};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 15" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 15"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
