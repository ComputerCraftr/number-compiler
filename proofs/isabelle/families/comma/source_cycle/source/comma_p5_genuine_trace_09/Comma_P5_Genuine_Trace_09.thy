theory Comma_P5_Genuine_Trace_09
  imports Comma_P5_Genuine_Trace_08.Comma_P5_Genuine_Trace_08
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_09"
  "comma_p5_genuine_trace_09" [(38,12,SOME 2)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_09};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 09" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 09"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
