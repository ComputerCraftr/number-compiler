theory Comma_CRT_Physical_Heads_4_5_Receivers
  imports Comma_CRT_Physical_Middle_Heads.Comma_CRT_Physical_Middle_Heads
begin

text \<open>
The ordered selector of the two remaining displacement-230 receiving
charts is checked on its local ports before their physical chart join.
\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Source_Charts
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_four_receiving_mux"
      [Entry (6,0,20),Entry (6,0,40)] lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_four_receiving_links", []),
    facts) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_four_receiving_links};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered receiving mux for the sector-four heads" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-four receiving proof depends on an oracle or skipped proof";
\<close>

end
