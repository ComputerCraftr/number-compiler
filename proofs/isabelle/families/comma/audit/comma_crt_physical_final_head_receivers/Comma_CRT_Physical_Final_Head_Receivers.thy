theory Comma_CRT_Physical_Final_Head_Receivers
  imports Comma_CRT_Physical_Lower_Heads.Comma_CRT_Physical_Lower_Heads
begin

ML \<open>
  val comma_crt_sector_one_heads = [(Comma_CRT_Source_Partition.North,2)];
\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {mux,...} = Comma_CRT_Physical_Head_Scope.plan thy comma_crt_sector_one_heads
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_one_receiving_mux" mux lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_one_receiving_links", []),
    facts) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_one_receiving_links};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered receiving mux for the sector-one head" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-one receiving proof depends on an oracle or skipped proof";
\<close>

end
