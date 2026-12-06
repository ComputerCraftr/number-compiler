theory Comma_CRT_Physical_Source_Sector_7
  imports Comma_CRT_Physical_Source_Sector_8.Comma_CRT_Physical_Source_Sector_8
begin

local_setup \<open>fn lthy =>
  let
    val (proofs,updated) = Comma_CRT_Physical_Source_Closure.publish 7 lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_7_source_receipts",[]),proofs) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_7_source_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector 7 source closure" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical source closure used an oracle or skipped proof";
\<close>

end
