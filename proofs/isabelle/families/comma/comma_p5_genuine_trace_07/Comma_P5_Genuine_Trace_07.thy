theory Comma_P5_Genuine_Trace_07
  imports Comma_P5_Genuine_Trace_06.Comma_P5_Genuine_Trace_06
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_07"
  "comma_p5_genuine_trace_07" [(48,0,NONE), (50,1,SOME 7), (57,2,NONE), (58,0,SOME 4), (49,3,NONE), (60,5,SOME 4)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_07};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 07" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 07"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
