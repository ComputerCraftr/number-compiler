theory Comma_CRT_Grouped_Batch_2_End
  imports Comma_CRT_Grouped_Rep2_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep2_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
