theory Comma_CRT_Grouped_Batch_5_15_End
  imports Comma_CRT_Grouped_Rep5_Slice
    Comma_CRT_Grouped_Rep15_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep5_slice comma_crt_grouped_rep15_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
