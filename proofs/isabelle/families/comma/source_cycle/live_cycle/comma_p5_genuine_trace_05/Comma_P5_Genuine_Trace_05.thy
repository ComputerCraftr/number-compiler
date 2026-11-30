theory Comma_P5_Genuine_Trace_05
  imports Comma_P5_Genuine_Trace_04.Comma_P5_Genuine_Trace_04
begin

local_setup \<open>Comma_P5_Genuine_Trace_Protocol.publish "Comma_P5_Genuine_Trace_05"
  "comma_p5_genuine_trace_05" [(28,2,SOME 6), (29,3,SOME 6), (36,4,NONE), (30,1,NONE), (35,3,NONE)]\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_trace_05};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace shard 05" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace shard 05"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
