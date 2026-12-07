theory Comma_CRT_Physical_Final_Head_Receivers
  imports Comma_CRT_Physical_Final_Head_Receivers_Low.Comma_CRT_Physical_Final_Head_Receivers_Low
begin

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {all,low,high} = comma_sector_one_partition thy
    val _ = if all = #all comma_sector_one_initial andalso low = #low comma_sector_one_initial
        andalso high = #high comma_sector_one_initial then ()
      else error "Sector-one source scope changed between checked partitions"
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_one_receiving_high" high lthy
    val links = Comma_CRT_Entry_Mux.Links.get (Proof_Context.theory_of (Local_Theory.target_of scope))
    val _ = if forall (fn (key,proof) =>
        (case Comma_CRT_Entry_Mux.Link_Keys.lookup links key of
          SOME retained => Thm.eq_thm_prop (proof,retained) | NONE => false))
        (Comma_CRT_Entry_Mux.Link_Keys.dest comma_sector_one_low_snapshot) then ()
      else error "Sector-one split discarded or changed a checked receiving link"
    val all_facts = @{thms comma_crt_sector_one_low_links} @ facts
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_one_receiving_links", []),
    all_facts) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_one_receiving_links};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered receiving mux for the sector-one head" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-one receiving proof depends on an oracle or skipped proof";
\<close>

end
