theory Comma_P5_Genuine_Trace_02
  imports Comma_P5_Genuine_Trace_01.Comma_P5_Genuine_Trace_01
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_02"
  "comma_p5_genuine_trace_02" [(8,1,NONE), (9,0,NONE), (13,0,SOME 5), (10,0,SOME 9), (14,4,SOME 5), (15,3,NONE), (16,2,NONE)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_02};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 02" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 02"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
