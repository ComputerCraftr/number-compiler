theory Comma_CRT_Grouped_Batch_79_8_End
  imports Comma_CRT_Grouped_Rep79_Slice
    Comma_CRT_Grouped_Rep8_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep79_slice comma_crt_grouped_rep8_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
