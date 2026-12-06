theory Comma_CRT_Future_Head_Seven
  imports Comma_CRT_Future_Head_Five.Comma_CRT_Future_Head_Five
begin

text \<open>The north and zero heads retain their distinct physical controls
and output readers while sharing the checked receiving summary.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.North,7),
      (Comma_CRT_Source_Partition.Zero,7)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val _ = if length pairs = 2 then () else error "Head scope lost a demanded output"
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_seven_outcomes",[]),checked) registered) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_seven_outcomes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north and zero seven physical outcomes" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Head outputs depend on an oracle or skipped proof";
\<close>

end
