theory Comma_CRT_Future_Head_Zero_Five
  imports Comma_CRT_Future_Head_Five.Comma_CRT_Future_Head_Five
begin

text \<open>Zero-five binds its physical control to the shared receiving summary.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.Zero,5)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_zero_five_outcomes",[]),checked) registered) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_zero_five_outcomes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "zero-five physical outcome" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Zero-five physical outcome depends on an oracle or skipped proof";
\<close>

end
