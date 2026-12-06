theory Comma_CRT_Future_Head_Five
  imports Comma_CRT_Future_Head_Upper_Zero.Comma_CRT_Future_Head_Upper_Zero
begin

text \<open>The north-five and zero-five heads use the same receiving summary.
Each keeps its own physical control and output reader.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.North,5),(Comma_CRT_Source_Partition.Zero,5)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_five_outcomes",[]),checked) registered) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_five_outcomes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north-five and zero-five physical outcomes" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "North-five and zero-five physical outcomes depend on an oracle or skipped proof";
\<close>

end
