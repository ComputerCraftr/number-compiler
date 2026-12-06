theory Comma_CRT_Physical_Demand_Heads
  imports Comma_CRT_Physical_Demand_Receivers.Comma_CRT_Physical_Demand_Receivers
begin

local_setup \<open>fn lthy =>
  let
    val requests = Comma_CRT_Physical_Head_Scope.sector_three_heads
    val (sources,scope) = Comma_CRT_Physical_Head_Scope.source_receipts requests lthy
    val ctxt = Local_Theory.target_of scope
    val heads = Comma_CRT_Physical_Head_Readout.issue ctxt requests
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_three_head_readouts", []),
    sources @ heads) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_three_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector-three head readout and receiving charts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-three head proof depends on an oracle or skipped proof";
\<close>

end
