theory Comma_CRT_Physical_Lower_Heads
  imports Comma_CRT_Physical_Demand_Heads.Comma_CRT_Physical_Demand_Heads
begin

ML \<open>
  val comma_crt_sector_two_heads =
    [(Comma_CRT_Source_Partition.Zero,2),(Comma_CRT_Source_Partition.North,3)];
\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {mux,...} = Comma_CRT_Physical_Head_Scope.plan thy comma_crt_sector_two_heads
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_two_receiving_mux" mux lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_two_receiving_links", []),
    facts) scope) end
\<close>

local_setup \<open>fn lthy =>
  let
    val (sources,scope) =
      Comma_CRT_Physical_Head_Scope.source_receipts comma_crt_sector_two_heads lthy
    val ctxt = Local_Theory.target_of scope
    val heads = Comma_CRT_Physical_Head_Readout.issue ctxt comma_crt_sector_two_heads
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_two_head_readouts", []),
    sources @ heads) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_two_receiving_links comma_crt_sector_two_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector-two head readout and ordered receiving charts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-two head proof depends on an oracle or skipped proof";
\<close>

end
