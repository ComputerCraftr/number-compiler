theory Comma_CRT_Entry_Mux
  imports Comma_CRT_Future_All_Heads.Comma_CRT_Future_All_Heads
    Comma_CRT_MDD_Mux.Comma_CRT_MDD_Mux
begin

text \<open>
The local arithmetic selector, guarded physical moves and ordered receiving
shape are checked with bindings to the original typed readers. Closing a
full chart still requires the checked physical receipts for the receivers.
\<close>

ML_file "crt_entry_reader_binding.ML"
ML_file "crt_entry_mux.ML"

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Source_Charts
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_six_mux"
      [Entry (6,0,0),Entry (6,0,42)] lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_six_mux_components", []), facts)
    scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_six_mux_components};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "sector six source selector and raw mux" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector six mux depends on an oracle or skipped proof";
\<close>

end
