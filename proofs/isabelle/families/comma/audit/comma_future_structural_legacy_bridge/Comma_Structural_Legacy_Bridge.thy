theory Comma_Structural_Legacy_Bridge
  imports Comma_Future_Structural_Check.Comma_Future_Structural_Check
    Comma_Decade_Summary_Semantic.Comma_Decade_Summary_Semantic
begin

text \<open>
This bridge preserves the separate legacy rectangle audit while it is still
registered.  Its premises are the old checked candidate and its conclusion
is consumed only by that audit instance.
\<close>

lemma comma_legacy_summary_semantic_checked:
  assumes checked: "comma_decade_summary_checked height terminal"
  shows "comma_semantic_summary_checked height terminal"
proof (unfold comma_semantic_summary_checked_def, intro allI impI)
  fix s assume admitted: "comma_decade_admitted s"
  have fast: "comma_fast_decade_summary_step height terminal s"
    by (rule comma_decade_summary_row[OF checked admitted])
  show "comma_decade_summary_step height terminal s"
    by (rule comma_fast_decade_summary_step_to_canonical[OF admitted fast])
qed

lemma comma_legacy_boundary_semantic_eq:
  "comma_semantic_total_boundary height terminal q = comma_fast_total_boundary height terminal q"
proof (cases "comma_boundary_valid q")
  case False
  then show ?thesis
    by (simp add: comma_semantic_total_boundary_def comma_fast_total_boundary_def)
next
  case True
  obtain kind a r where q: "q=(kind,a,r)" by (cases q) auto
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using True by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)
  have budget: "Suc (9-comma_sector_number (comma_finite_initial q))\<le>9"
    using admitted by (cases "comma_finite_initial q") auto
  have fast: "comma_fast_round_aux 9 r (comma_finite_initial q) =
    snd (snd (comma_round_close r (comma_finite_initial q)))"
    by (rule comma_fast_round_aux_correct[OF admitted budget])
  show ?thesis using True fast
    by (simp only: comma_semantic_total_boundary_def comma_fast_total_boundary_def
      if_True q snd_conv)
qed

lemma comma_legacy_case_one: "(case (1::nat) of 0 \<Rightarrow> a | Suc n \<Rightarrow> f n) = f 0"
  by simp

ML \<open>
  val checked = @{thms comma_legacy_summary_semantic_checked comma_legacy_boundary_semantic_eq comma_legacy_case_one};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Legacy structural audit depends on an untrusted proof";
\<close>

end
