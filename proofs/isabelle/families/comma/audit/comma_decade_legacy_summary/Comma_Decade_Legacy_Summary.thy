theory Comma_Decade_Legacy_Summary
  imports Comma_Decade_Orbit.Comma_Decade_Orbit_Quotient
    Comma_Fast_Control.Comma_Fast_Kernel
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

text \<open>Compatibility owner for the independently checked rectangular
summary and its original fast-control recurrence. The canonical source
summary and ordered physical actions do not depend on this audit.\<close>

definition comma_fast_decade_summary_step ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
   (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow>
   comma_decade_state \<Rightarrow> bool" where
  "comma_fast_decade_summary_step height terminal s =
    comma_decade_summary_step_for comma_fast_decade_control height terminal s"

lemma comma_fast_decade_summary_step_correct:
  assumes admitted: "comma_decade_admitted s"
  shows "comma_fast_decade_summary_step height terminal s =
    comma_decade_summary_step height terminal s"
  using comma_fast_decade_control_correct[OF admitted]
  by (simp add: comma_fast_decade_summary_step_def comma_decade_summary_step_def
      comma_decade_summary_step_for_def)

lemma comma_fast_decade_summary_step_to_canonical:
  assumes admitted: "comma_decade_admitted s"
    and fast: "comma_fast_decade_summary_step height terminal s"
  shows "comma_decade_summary_step height terminal s"
  using comma_fast_decade_summary_step_correct[OF admitted] fast by simp

definition comma_decade_summary_checked ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
   (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow> bool" where
  "comma_decade_summary_checked height terminal =
    list_all (\<lambda>r. list_all
      (\<lambda>x. comma_fast_decade_summary_step height terminal (Comma_Decade r x))
      [0..<91]) [0..<924]"

definition comma_fast_decade_summary_range ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
   (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_fast_decade_summary_range height terminal lo hi =
    list_all (\<lambda>r. list_all
      (\<lambda>x. comma_fast_decade_summary_step height terminal (Comma_Decade r x))
      [0..<91]) [lo..<hi]"

lemma comma_fast_decade_summary_range_join:
  assumes "lo\<le>mid" "mid\<le>hi"
  shows "comma_fast_decade_summary_range height terminal lo hi =
    (comma_fast_decade_summary_range height terminal lo mid \<and>
     comma_fast_decade_summary_range height terminal mid hi)"
  using assms by (auto simp: comma_fast_decade_summary_range_def list_all_iff)

lemma comma_fast_decade_summary_range_full:
  "comma_fast_decade_summary_range height terminal 0 924=comma_decade_summary_checked height terminal"
  by (simp only: comma_fast_decade_summary_range_def comma_decade_summary_checked_def)

lemma comma_decade_summary_row:
  assumes "comma_decade_summary_checked height terminal" "comma_decade_admitted s"
  shows "comma_fast_decade_summary_step height terminal s"
  using assms unfolding comma_decade_summary_checked_def comma_decade_rectangle by blast

theorem comma_fast_decade_summary_recurrence_sound:
  assumes recurrence: "\<And>s. comma_decade_admitted s \<Longrightarrow>
      comma_fast_decade_summary_step height terminal s"
    and valid: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (height s) (terminal s)"
proof -
  have canonical: "\<And>q. comma_decade_admitted q \<Longrightarrow>
      comma_decade_summary_step height terminal q"
  proof -
    fix q assume q_valid: "comma_decade_admitted q"
    have fast: "comma_fast_decade_summary_step height terminal q"
      by (rule recurrence[OF q_valid])
    show "comma_decade_summary_step height terminal q"
      by (rule comma_fast_decade_summary_step_to_canonical[OF q_valid fast])
  qed
  show ?thesis by (rule comma_decade_summary_recurrence_sound[OF canonical valid])
qed

theorem comma_decade_summary_checked_sound:
  assumes "comma_decade_summary_checked height terminal" "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (height s) (terminal s)"
proof (rule comma_decade_summary_recurrence_sound)
  fix q assume q_valid: "comma_decade_admitted q"
  have fast: "comma_fast_decade_summary_step height terminal q"
    by (rule comma_decade_summary_row[OF assms(1) q_valid])
  show "comma_decade_summary_step height terminal q"
    by (rule comma_fast_decade_summary_step_to_canonical[OF q_valid fast])
qed (rule assms(2))

corollary comma_decade_summary_checked_exact_height:
  assumes "comma_decade_summary_checked height terminal" "comma_decade_admitted s"
  shows "comma_decade_finishes s (Suc (height s))"
  by (rule comma_decade_exact_summary_finishes[OF comma_decade_summary_checked_sound[OF assms]])

lemma comma_fast_decade_control_orbit_congruent:
  assumes "x\<le>90" "y\<le>90" "comma_offset_orbit x=comma_offset_orbit y"
  shows "comma_fast_decade_control (Comma_Decade r x)=
    comma_fast_decade_control (Comma_Decade r y)"
proof -
  have sectors: "comma_fast_sector_target r (Comma_Entry 1 0 x)=
    comma_fast_sector_target r (Comma_Entry 1 0 y)"
    by (rule comma_sector_one_orbit_congruent[OF assms])
  have rounds: "comma_fast_round_aux 9 r (Comma_Entry 1 0 x)=
    comma_fast_round_aux 9 r (Comma_Entry 1 0 y)"
    using comma_fast_round_aux_eval[of 9 r "Comma_Entry 1 0 x"]
      comma_fast_round_aux_eval[of 9 r "Comma_Entry 1 0 y"]
    by (simp only: sectors)
  show ?thesis by (simp only: comma_fast_decade_control.simps rounds)
qed

lemma comma_fast_decade_control_orbit_representative:
  assumes "x\<le>90"
  shows "comma_fast_decade_control (Comma_Decade r x)=
    comma_fast_decade_control (Comma_Decade r (comma_offset_representative x))"
  by (rule comma_fast_decade_control_orbit_congruent[OF assms
    comma_offset_representative_admitted(1)])
    (simp only: comma_offset_representative_admitted(2))

text \<open>Candidate summaries may be transported only when both labels agree.
Control equality alone never authenticates a supplied height or terminal table.\<close>
lemma comma_decade_summary_step_orbit_transport:
  assumes offset: "x\<le>90"
    and height: "h (Comma_Decade r x)=h (Comma_Decade r (comma_offset_representative x))"
    and terminal: "t (Comma_Decade r x)=t (Comma_Decade r (comma_offset_representative x))"
  shows "comma_fast_decade_summary_step h t (Comma_Decade r x)=
    comma_fast_decade_summary_step h t (Comma_Decade r (comma_offset_representative x))"
  by (simp only: comma_fast_decade_summary_step_def
    comma_decade_summary_step_for_def
    comma_fast_decade_control_orbit_representative[OF offset] height terminal)

text \<open>This compatibility conversion concerns an independently checked
legacy rectangle.  Its fast-control refinement is not native source authority.\<close>

lemma comma_checked_summary_to_semantic:
  assumes checked: "comma_decade_summary_checked height terminal"
  shows "comma_semantic_summary_checked height terminal"
proof (unfold comma_semantic_summary_checked_def, intro allI impI)
  fix s assume admitted: "comma_decade_admitted s"
  have fast: "comma_fast_decade_summary_step height terminal s"
    by (rule comma_decade_summary_row[OF checked admitted])
  show "comma_decade_summary_step height terminal s"
    by (rule comma_fast_decade_summary_step_to_canonical[OF admitted fast])
qed

ML \<open>
  val checked = @{thms comma_fast_decade_summary_step_correct
    comma_fast_decade_summary_recurrence_sound comma_decade_summary_checked_sound
    comma_decade_summary_checked_exact_height comma_fast_decade_control_orbit_congruent
    comma_fast_decade_control_orbit_representative comma_decade_summary_step_orbit_transport
    comma_checked_summary_to_semantic};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Legacy summary compatibility uses an untrusted proof";
\<close>
end
