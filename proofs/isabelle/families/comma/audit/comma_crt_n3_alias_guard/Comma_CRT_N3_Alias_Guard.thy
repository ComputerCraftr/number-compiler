theory Comma_CRT_N3_Alias_Guard
  imports Comma_CRT_N3_Guarded_Row.Comma_CRT_N3_Guarded_Row
    Comma_CRT_Guarded_Row_Binding.Comma_CRT_Guarded_Row_Binding
    Comma_CRT_Source_Output_Transport.Comma_CRT_Source_Output_Transport
begin

text \<open>The admitted north-three selector has two distinct future rows
with the same first output. One checked rectangle preserves both ordered
receiving responses without building a proof for each phase.\<close>

lemma comma_crt_guarded_row_immediate_fork:
  assumes "selector c = Some cid" "output kind digit c = Some (0,Comma_Terminal_Fork a)"
    "comma_future_labeled_output_lookup rows cid = Some (0,Comma_Terminal_Fork a)"
    "receiving Comma_N a (comma_crt_shifted_clock 0 c) = Some n"
    "receiving Comma_Z a (comma_crt_shifted_clock 0 c) = Some z"
    "comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (Some n,Some z)"
  shows "comma_crt_guarded_row_receipt rows selector receiving output kind digit c"
  by (rule comma_crt_guarded_row_fork[where height=0]) (use assms in simp_all)

ML_file "crt_guarded_row_fold.ML"
ML_file "crt_full_head_compiler.ML"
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
