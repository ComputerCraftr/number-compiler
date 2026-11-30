theory Comma_P5_Genuine_Trace_03
  imports Comma_P5_Genuine_Trace_02.Comma_P5_Genuine_Trace_02
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_03"
  "comma_p5_genuine_trace_03" [(17,13,SOME 3)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_03};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 03" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 03"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
