theory Comma_CRT_Physical_Demand_Receivers
  imports Comma_CRT_Physical_Heads_4_5.Comma_CRT_Physical_Heads_4_5
begin

text \<open>
The source frontier for the next boundary heads determines which ordered
receiving selectors are checked before attempting their physical joins.
\<close>

ML_file "crt_physical_head_scope.ML"

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {mux,...} = Comma_CRT_Physical_Head_Scope.plan thy Comma_CRT_Physical_Head_Scope.sector_three_heads
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_three_receiving_mux" mux lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_three_receiving_links", []),
    facts) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_three_receiving_links};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered receiving mux for the sector-three heads" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-three receiving proof depends on an oracle or skipped proof";
\<close>

end
