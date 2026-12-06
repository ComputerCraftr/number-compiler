theory Comma_CRT_Grouped_Batch_16_26_End
  imports Comma_CRT_Grouped_Rep16_Slice
    Comma_CRT_Grouped_Rep26_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep16_slice comma_crt_grouped_rep26_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
