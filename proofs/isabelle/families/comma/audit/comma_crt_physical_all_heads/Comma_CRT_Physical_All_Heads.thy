theory Comma_CRT_Physical_All_Heads
  imports Comma_CRT_Physical_Final_Head_Receivers.Comma_CRT_Physical_Final_Head_Receivers
begin

text \<open>
All registered north and zero heads have complete source receipts for their
first typed control read. Future class transport also needs every ordered
child and summary label on the receiving graph.
\<close>

local_setup \<open>fn lthy =>
  let
    val (sources,scope) =
      Comma_CRT_Physical_Head_Scope.source_receipts comma_crt_sector_one_heads lthy
    val ctxt = Local_Theory.target_of scope
    val {heads,...} = Comma_CRT_Future_Head_Registry.require (Proof_Context.theory_of ctxt)
    val requests = map (fn ({side,digit,...}: Comma_CRT_Boundary_Head_Adapter.head) => (side,digit)) heads
    val checked = Comma_CRT_Physical_Head_Readout.issue ctxt requests
  in #2 (Local_Theory.note ((Binding.name "comma_crt_all_physical_head_readouts", []),
    sources @ checked) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_all_physical_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "all first physical control reads" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical head catalogue uses an oracle or skipped proof";
\<close>

end
