theory Comma_CRT_Grouped_Batch_39_49_End
  imports Comma_CRT_Grouped_Rep39_Slice
    Comma_CRT_Grouped_Rep49_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep39_slice comma_crt_grouped_rep49_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
