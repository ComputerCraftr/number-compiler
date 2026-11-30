theory Comma_P5_Genuine_Trace_04
  imports Comma_P5_Genuine_Trace_03.Comma_P5_Genuine_Trace_03
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_04"
  "comma_p5_genuine_trace_04" [(18,2,SOME 3), (26,0,SOME 7), (27,0,SOME 2), (19,4,SOME 2), (20,6,SOME 7), (24,5,SOME 8), (25,1,SOME 5)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_04};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 04" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 04"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
