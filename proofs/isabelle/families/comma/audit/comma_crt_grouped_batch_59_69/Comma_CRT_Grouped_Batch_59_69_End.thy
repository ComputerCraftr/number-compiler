theory Comma_CRT_Grouped_Batch_59_69_End
  imports Comma_CRT_Grouped_Rep59_Slice
    Comma_CRT_Grouped_Rep69_Slice
begin

ML \<open>
  val checked = @{thms comma_crt_grouped_rep59_slice comma_crt_grouped_rep69_slice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT batch depends on an oracle or skipped proof";
\<close>

end
