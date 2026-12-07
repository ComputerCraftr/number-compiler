theory Comma_CRT_Full_Head_Compiler
  imports Comma_CRT_Guarded_Row_Binding.Comma_CRT_Guarded_Row_Binding
    Comma_CRT_Future_All_Heads.Comma_CRT_Future_All_Heads
begin

text \<open>A guarded class selector composes an authenticated ordered output
and its two receiving ports. The compiler requires checked source-owned
receipts from each caller.\<close>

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

ML \<open>
  val checked = @{thms comma_crt_guarded_row_immediate_fork};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "guarded immediate fork" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Guarded immediate fork depends on an oracle or skipped proof";
\<close>

end
