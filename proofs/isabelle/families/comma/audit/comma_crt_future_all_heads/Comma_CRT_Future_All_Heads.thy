theory Comma_CRT_Future_All_Heads
  imports Comma_CRT_Real_Heads_Source.Comma_CRT_Real_Heads_Source
    Comma_CRT_Synchronized.Comma_CRT_Synchronized
begin

text \<open>The named arena is still an untrusted proposal. Source partitions
authenticate individual head reads under their checked clock guards.\<close>
ML_file "crt_future_all_heads.ML"
local_setup \<open>Comma_CRT_Future_All_Heads.publish_arena\<close>

ML \<open>
  val checked = @{thms comma_crt_source_boundary_actions};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "head source interface" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Head source interface depends on an oracle or skip";
\<close>
end
