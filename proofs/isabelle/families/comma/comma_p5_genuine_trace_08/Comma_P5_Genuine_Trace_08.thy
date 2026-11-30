theory Comma_P5_Genuine_Trace_08
  imports Comma_P5_Genuine_Trace_07.Comma_P5_Genuine_Trace_07
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_08"
  "comma_p5_genuine_trace_08" [(59,1,SOME 9), (69,2,SOME 2), (70,0,NONE), (68,1,NONE), (79,0,SOME 3), (80,1,SOME 2), (90,2,SOME 9)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_08};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 08" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 08"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
