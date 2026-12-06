theory Comma_CRT_Future_Head_North_Six_Eight
  imports Comma_CRT_Future_Head_Seven.Comma_CRT_Future_Head_Seven
begin

local_setup \<open>fn lthy =>
  let
    val (pairs,updated) = Comma_CRT_Future_Head_Outcomes.issue [(Comma_CRT_Source_Partition.North,6),(Comma_CRT_Source_Partition.North,8)] lthy
    val checked = maps (fn (view,readout) => [view,readout]) pairs
    val _ = if length pairs = 2 then () else error "Incomplete Future head output scope"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_future_north_six_eight_outcomes",[]),checked) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_north_six_eight_outcomes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north 6, north 8 exact outputs" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical Future output depends on an oracle or skipped proof";
\<close>

end
