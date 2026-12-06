theory Comma_Structural_Legacy_Checker_Smoke
  imports Comma_Structural_Legacy_Bridge
    Comma_Decade_Summary_Kernel.Comma_Decade_Summary_Kernel
    Comma_Future_Rank_Data.Comma_Rank_Data
begin

text \<open>
The optional audit's existing checker is exercised on a single phase.  This
local regression checks its bridge to the semantic future consumer, while the
separate registered audit retains its complete coverage obligation.

A complete valid summary-provider fixture is intentionally pending until a
source-first CRT producer supplies a closed theorem for the exact height and
terminal functions.  This smoke does not manufacture one from the old table or
run the 924-phase Future instance.
\<close>

ML_file "../comma_future_rank_data/rank_table_lookup.ML"
ML_file "../comma_future_structural_instance/future_structural_check.ML"

local_setup \<open>fn lthy =>
  let
    val height = @{term comma_decade_rank_candidate_on_valid}
    val terminal = @{term comma_decade_terminal_candidate_on_valid}
    val bad_height = @{term "\<lambda>_::comma_decade_state. 0"}
    val bad_terminal = @{term "\<lambda>_::comma_decade_state. Comma_Terminal_Landmine"}
    val foreign = Thm.reflexive @{cterm "0::nat"}
    val base_source: Comma_Future_Structural_Instance_Check.summary_source = {
      height=height, terminal=terminal, evaluation_context=lthy, stats=fn () => "smoke"}
    val wrong_terminal_source = {height=height, terminal=bad_terminal,
      evaluation_context=lthy, stats=fn () => "wrong-terminal"}
    val foreign_height_source = {height=bad_height, terminal=terminal,
      evaluation_context=lthy, stats=fn () => "foreign-height"}
    fun rejected source theorem =
      (case Exn.capture (fn () =>
          Comma_Future_Structural_Instance_Check.make_with_summary lthy source theorem) () of
        Exn.Exn (ERROR message) =>
          String.isSubstring "does not prove its exact height/terminal" message
      | _ => false)
    val wrong_terminal_rejected = rejected wrong_terminal_source foreign
    val foreign_height_rejected = rejected foreign_height_source foreign
    val unrelated_proof_rejected = rejected base_source foreign
    val _ = if wrong_terminal_rejected andalso foreign_height_rejected andalso
        unrelated_proof_rejected then ()
      else error "Summary provider accepted a wrong terminal, foreign height, or unrelated theorem"
    val engine = Comma_Future_Structural_Instance_Check.make_candidate_preview lthy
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
