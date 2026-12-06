theory Comma_Decade_Summary_Checked
  imports Comma_Decade_Summary_Part11.Comma_Decade_Summary_Part11
begin

text \<open>The release summary checks candidate labels for every admitted state, but evaluates
decade control once per offset-orbit representative and phase. The checked
control transport restores the exact original occurrence before publication.  It does not replay up to 27 rounds and it does not accept a generated
successor table.  The existing rank candidate is used here as exact crossing
height; the separate terminal candidate is propagated by the same checked local
recurrence.\<close>


local_setup \<open>fn lthy =>
  let
    val ranges = [
      (0,77,@{thm comma_decade_summary_part_00_checked}),
      (77,154,@{thm comma_decade_summary_part_01_checked}),
      (154,231,@{thm comma_decade_summary_part_02_checked}),
      (231,308,@{thm comma_decade_summary_part_03_checked}),
      (308,385,@{thm comma_decade_summary_part_04_checked}),
      (385,462,@{thm comma_decade_summary_part_05_checked}),
      (462,539,@{thm comma_decade_summary_part_06_checked}),
      (539,616,@{thm comma_decade_summary_part_07_checked}),
      (616,693,@{thm comma_decade_summary_part_08_checked}),
      (693,770,@{thm comma_decade_summary_part_09_checked}),
      (770,847,@{thm comma_decade_summary_part_10_checked}),
      (847,924,@{thm comma_decade_summary_part_11_checked})]
    val (_,_,checked_range) = Comma_Decade_Summary_Kernel.reduce_ranges lthy ranges
    val full_rule = Drule.infer_instantiate lthy
      [(("height",0), @{cterm comma_decade_rank_candidate_on_valid}),
       (("terminal",0), @{cterm comma_decade_terminal_candidate_on_valid})]
      @{thm comma_fast_decade_summary_range_full}
    val full = Simplifier.simplify
      (Comma_Entry_Arithmetic.natural_context lthy |> Simplifier.add_simps [checked_range])
      full_rule
    val expected = @{prop "comma_decade_summary_checked
      comma_decade_rank_candidate_on_valid comma_decade_terminal_candidate_on_valid"}
    val _ = if Thm.prop_of full aconv expected andalso Thm.nprems_of full=0
        andalso null (Thm.hyps_of full) andalso null (Thm_Deps.all_oracles [full])
        andalso not (Thm_Deps.has_skip_proof [full])
      then () else error ("Incomplete decade summary coverage: conclusion=" ^
        Syntax.string_of_term lthy (Thm.prop_of full) ^
        "; expected=" ^ Syntax.string_of_term lthy expected ^
        "; premises=" ^ Int.toString (Thm.nprems_of full) ^
        "; hypotheses=" ^ Int.toString (length (Thm.hyps_of full)) ^
        "; oracles=" ^ Int.toString (length (Thm_Deps.all_oracles [full])) ^
        "; skipped=" ^ Bool.toString (Thm_Deps.has_skip_proof [full]))
  in #2 (Local_Theory.note
    ((Binding.name "comma_decade_summary_candidate_checked", []), [full]) lthy) end\<close>

corollary comma_decade_summary_candidate_exact:
  assumes "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (comma_decade_rank_candidate_on_valid s)
    (comma_decade_terminal_candidate_on_valid s)"
  by (rule comma_decade_summary_checked_sound
    [OF comma_decade_summary_candidate_checked assms])

corollary comma_summary_boundary_candidate_correct:
  assumes "comma_boundary_valid q"
  obtains outcome where
    "comma_semantic_total_boundary comma_decade_rank_candidate_on_valid
      comma_decade_terminal_candidate_on_valid q = Some outcome"
    "comma_boundary_summary_semantics q outcome"
  by (rule comma_summary_candidate_boundary_from_check
    [OF comma_checked_summary_to_semantic[OF comma_decade_summary_candidate_checked] assms that])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_decade_summary_candidate_checked comma_decade_summary_candidate_exact
      comma_summary_boundary_candidate_correct})
    then () else error "Concrete decade summary depends on an oracle";
\<close>

end
