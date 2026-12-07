theory Comma_CRT_Z8_Output_Transport
  imports Comma_CRT_Z8_Guarded_Join.Comma_CRT_Z8_Guarded_Join
begin

text \<open>Pointwise output equality transports the complete ordered receipt;
no equality of successor ports is inferred or changed.\<close>

lemma comma_crt_guarded_row_replace_output:
  assumes "first kind digit c = second kind digit c"
    "comma_crt_guarded_row_receipt rows selector receiving first kind digit c"
  shows "comma_crt_guarded_row_receipt rows selector receiving second kind digit c"
  using assms by (simp only: comma_crt_guarded_row_receipt_def)

ML \<open>
  val checked = @{thms comma_crt_guarded_row_replace_output};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "ordered output transport" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Ordered output transport uses an oracle or skipped proof";
\<close>

end
