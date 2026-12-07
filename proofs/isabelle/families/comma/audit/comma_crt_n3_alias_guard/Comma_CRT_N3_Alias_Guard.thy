theory Comma_CRT_N3_Alias_Guard
  imports Comma_CRT_N3_Guarded_Row.Comma_CRT_N3_Guarded_Row
    Comma_CRT_Full_Head_Compiler.Comma_CRT_Full_Head_Compiler
    Comma_CRT_Source_Output_Transport.Comma_CRT_Source_Output_Transport
begin

text \<open>The admitted north-three selector has two distinct future rows
with the same first output. One checked rectangle preserves both ordered
receiving responses without building a proof for each phase.\<close>

ML_file "crt_n3_alias_guard.ML"
local_setup \<open>Comma_CRT_N3_Alias_Guard.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_output_alias_guard};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N3 exact output alias guard" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N3 output alias guard uses an oracle or skipped proof";
\<close>
end
