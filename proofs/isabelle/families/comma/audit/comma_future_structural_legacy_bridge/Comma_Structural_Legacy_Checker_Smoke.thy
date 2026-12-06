theory Comma_Structural_Legacy_Checker_Smoke
  imports Comma_Structural_Legacy_Bridge
    Comma_Decade_Summary_Kernel.Comma_Decade_Summary_Kernel
    Comma_Future_Rank_Data.Comma_Rank_Data
begin

text \<open>
The optional audit's existing checker is exercised on a single phase.  This
local regression checks its bridge to the semantic future consumer, while the
separate registered audit retains its complete coverage obligation.
\<close>

ML_file "../comma_future_rank_data/rank_table_lookup.ML"
ML_file "../comma_future_structural_instance/future_structural_check.ML"

local_setup \<open>fn lthy =>
  let
    val engine = Comma_Future_Structural_Instance_Check.make lthy
    val checked = Comma_Future_Structural_Instance_Check.range lthy engine (0,1)
    val _ = if null (Thm_Deps.all_oracles [checked]) andalso
        not (Thm_Deps.has_skip_proof [checked]) then ()
      else error "Legacy structural smoke depends on untrusted proof"
  in #2 (Local_Theory.note
    ((Binding.name "comma_structural_legacy_single_phase_smoke", []), [checked]) lthy) end\<close>

ML \<open>
  val checked = @{thms comma_structural_legacy_single_phase_smoke};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Legacy structural audit depends on an untrusted proof";
\<close>

end
