theory Comma_CRT_N7_Full_Head
  imports Comma_CRT_Complete_Source_Outputs.Comma_CRT_Complete_Source_Outputs
    Comma_CRT_Class_Readers.Comma_CRT_Class_Readers
    Comma_CRT_Indexed_Future_Payloads.Comma_CRT_Indexed_Future_Payloads
    Comma_CRT_N3_Alias_Guard.Comma_CRT_N3_Alias_Guard
    Comma_CRT_Guarded_Head_Issuer.Comma_CRT_Guarded_Head_Issuer
begin

text \<open>The full head uses the registered source outputs, one class payload
owner, and the same ordered selector dispatcher at both shifted ports.\<close>

ML_file "crt_n7_full_head.ML"
local_setup \<open>Comma_CRT_N7_Full_Head.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n7_full_head_binding comma_crt_n7_source_output_projection
    comma_crt_n7_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "N7 full-head binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N7 full-head binding uses an oracle or skipped proof";
\<close>
end
