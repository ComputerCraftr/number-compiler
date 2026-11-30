theory Comma_P5_Genuine_Trace_06
  imports Comma_P5_Genuine_Trace_05.Comma_P5_Genuine_Trace_05
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_06"
  "comma_p5_genuine_trace_06" [(37,0,SOME 8), (46,3,SOME 5), (47,8,NONE), (39,2,NONE), (40,0,SOME 6)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_06};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 06" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 06"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
