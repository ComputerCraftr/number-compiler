theory Comma_P5_Genuine_Trace_01
  imports Comma_P5_Genuine_Trace_00.Comma_P5_Genuine_Trace_00
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_01"
  "comma_p5_genuine_trace_01" [(7,19,NONE)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_01};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 01" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 01"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
