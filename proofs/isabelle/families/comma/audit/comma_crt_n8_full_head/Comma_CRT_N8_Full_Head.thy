theory Comma_CRT_N8_Full_Head
  imports Comma_CRT_N8_Lane3.Comma_CRT_N8_Lane3
begin

text \<open>The four source guards are joined on the same clock axis.\<close>

ML_file "crt_n8_full_head.ML"
local_setup \<open>Comma_CRT_N8_Full_Head.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n8_full_head_binding comma_crt_n8_source_output_projection};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "N8 full-head binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N8 full-head binding uses an oracle or skipped proof";
\<close>
end
