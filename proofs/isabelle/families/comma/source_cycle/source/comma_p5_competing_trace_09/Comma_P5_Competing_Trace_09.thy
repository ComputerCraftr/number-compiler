theory Comma_P5_Competing_Trace_09
  imports Comma_P5_Competing_Trace_Protocol.Comma_P5_Competing_Trace_Protocol
begin

local_setup \<open>Comma_P5_Competing_Trace_Protocol.publish "Comma_P5_Competing_Trace_09"
  "comma_p5_competing_trace_09" [(false, 2, 3, 4, 3), (false, 2, 4, 1, 3), (false, 2, 782, 0, 9), (false, 2, 798, 0, 6), (false, 2, 839, 3, 2), (false, 2, 868, 3, 2), (false, 2, 892, 2, 8), (false, 2, 899, 2, 2), (false, 2, 901, 5, 8), (false, 2, 904, 4, 9), (false, 2, 909, 5, 3), (false, 2, 914, 6, 6)]\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_trace_09};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing trace 09" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace 09"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
