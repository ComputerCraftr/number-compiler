theory Comma_CRT_Future_Head_Upper_Zero
  imports Comma_CRT_Future_Head_North_Nine.Comma_CRT_Future_Head_North_Nine
begin

text \<open>Both upper zero heads use the same receiving summary. Their
physical controls and their output readers are checked independently.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.Zero,8),(Comma_CRT_Source_Partition.Zero,9)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_upper_zero_outcomes",[]),checked) registered) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_upper_zero_outcomes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "upper zero physical outcomes" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Upper zero physical outcomes depend on an oracle or skipped proof";
\<close>

end
