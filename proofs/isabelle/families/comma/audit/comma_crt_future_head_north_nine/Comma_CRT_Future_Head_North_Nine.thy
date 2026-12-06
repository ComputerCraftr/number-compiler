theory Comma_CRT_Future_Head_North_Nine
  imports Comma_CRT_Future_Head_Outcomes.Comma_CRT_Future_Head_Outcomes
begin

text \<open>The north-nine boundary uses the same issued receiving summary
with its own exact physical control and projected output.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.North,9)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_north_nine_outcome",[]),checked) registered) end
\<close>

ML \<open>
  val views = @{thms comma_crt_future_north_nine_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north-nine physical outcome" views;
  val _ = if null (Thm_Deps.all_oracles views) andalso not (Thm_Deps.has_skip_proof views)
    then () else error "North-nine physical outcome depends on an oracle or skipped proof";
\<close>

end
