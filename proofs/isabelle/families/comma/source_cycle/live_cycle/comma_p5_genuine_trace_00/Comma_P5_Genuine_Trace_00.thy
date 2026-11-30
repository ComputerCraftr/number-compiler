theory Comma_P5_Genuine_Trace_00
  imports Comma_P5_Genuine_Trace_Protocol.Comma_P5_Genuine_Trace_Protocol
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_00"
  "comma_p5_genuine_trace_00" [(0,3,SOME 4), (6,0,NONE), (2,1,NONE), (3,5,SOME 2), (4,1,SOME 8), (5,1,SOME 4)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_00};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 00" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 00"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
