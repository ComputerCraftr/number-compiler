theory Comma_Representative_Summary_Check
  imports Comma_Representative_Summary.Comma_Representative_Summary
    Comma_Decade_Summary_Kernel.Comma_Decade_Summary_Kernel
begin

definition comma_representative_summary_range ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
    (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_representative_summary_range height terminal lo hi =
    list_all (\<lambda>r. list_all (\<lambda>x. comma_fast_decade_summary_step
      (height \<circ> comma_summary_orbit_state) (terminal \<circ> comma_summary_orbit_state)
      (Comma_Decade r x)) comma_offset_representatives) [lo..<hi]"

lemma comma_representative_summary_range_join:
  assumes "lo \<le> mid" "mid \<le> hi"
  shows "comma_representative_summary_range height terminal lo hi =
    (comma_representative_summary_range height terminal lo mid \<and>
     comma_representative_summary_range height terminal mid hi)"
  using assms by (auto simp: comma_representative_summary_range_def list_all_iff)

theorem comma_representative_summary_range_sound:
  assumes complete: "comma_representative_summary_range height terminal 0 924"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (height (comma_summary_orbit_state s))
    (terminal (comma_summary_orbit_state s))"
proof (rule comma_representative_summary_recurrence_sound[OF _ admitted])
  fix r x :: nat
  assume phase: "r < 924" and representative: "x \<in> set comma_offset_representatives"
  have fast: "comma_fast_decade_summary_step
    (height \<circ> comma_summary_orbit_state) (terminal \<circ> comma_summary_orbit_state)
    (Comma_Decade r x)"
    using complete phase representative
    by (auto simp: comma_representative_summary_range_def list_all_iff)
  have bound: "x \<le> 90"
    using representative by (auto simp: comma_offset_representatives_def)
  have valid: "comma_decade_admitted (Comma_Decade r x)"
    using phase bound by simp
  show "comma_decade_summary_step
    (height \<circ> comma_summary_orbit_state) (terminal \<circ> comma_summary_orbit_state)
    (Comma_Decade r x)"
    using comma_fast_decade_summary_step_correct[OF valid] fast by simp
qed

definition comma_representative_rank_candidate :: "comma_decade_state \<Rightarrow> nat option" where
  "comma_representative_rank_candidate s = (if comma_decade_admitted s then
    Some (comma_decade_rank_candidate_on_valid (comma_summary_orbit_state s)) else None)"

definition comma_representative_terminal_candidate ::
  "comma_decade_state \<Rightarrow> comma_decade_terminal option" where
  "comma_representative_terminal_candidate s = (if comma_decade_admitted s then
    Some (comma_decade_terminal_candidate_on_valid (comma_summary_orbit_state s)) else None)"

lemma comma_representative_candidates_invalid:
  assumes "\<not> comma_decade_admitted s"
  shows "comma_representative_rank_candidate s = None"
    "comma_representative_terminal_candidate s = None"
  using assms by (simp_all add: comma_representative_rank_candidate_def
    comma_representative_terminal_candidate_def)

ML_file "representative_checker.ML"

local_setup \<open>fn lthy =>
  let
    val engine = Comma_Decade_Summary_Kernel.make lthy
    val rank = @{term comma_decade_rank_candidate_on_valid}
    val terminal = @{term comma_decade_terminal_candidate_on_valid}
    val checked = Comma_Representative_Summary_Checker.range lthy engine rank terminal (0,1)
    val altered = @{term "\<lambda>s. if s = Comma_Decade 0 0 then 0
      else comma_decade_rank_candidate_on_valid s"}
    val rejected = Exn.capture (fn () =>
      Comma_Representative_Summary_Checker.range lthy engine altered terminal (0,1)) ()
    val _ = (case rejected of Exn.Exn _ => ()
      | Exn.Res _ => error "Changed admitted representative rank was accepted")
    val invalid = Exn.capture (fn () =>
      Comma_Representative_Summary_Checker.range lthy engine rank terminal (924,925)) ()
    val _ = (case invalid of Exn.Exn (ERROR message) =>
        if message = "Representative summary phase range is outside its admitted domain" then ()
        else error "Invalid representative range had an unexpected failure"
      | _ => error "Invalid representative range was accepted")
  in #2 (Local_Theory.note
    ((Binding.name "comma_representative_summary_phase_zero_checked", []), [checked]) lthy) end\<close>

ML \<open>
  val candidate = @{thms comma_representative_summary_range_join
    comma_representative_summary_range_sound comma_representative_candidates_invalid
    comma_representative_summary_phase_zero_checked};
  val _ = if null (Thm_Deps.all_oracles candidate) andalso
      not (Thm_Deps.has_skip_proof candidate) then ()
    else error "Representative candidate check has untrusted proof dependencies";
  val release_attempt = Exn.capture (fn () =>
    Comma_Proof_Dependency_Audit.require_native_clean @{context}
      "representative candidate is not release authority" candidate) ();
  val _ = (case release_attempt of Exn.Exn (ERROR message) =>
      if String.isSubstring "depends on retired production paths" message then ()
      else error ("Unexpected authority-audit refusal: " ^ message)
    | _ => error "Legacy representative candidate passed the native authority audit");
\<close>

end
