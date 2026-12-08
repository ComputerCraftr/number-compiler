theory Reverse_Q19_Uniform_Erosion_Induction
  imports "Reverse_Q19_Uniform_Erosion.Reverse_Q19_Uniform_Erosion"
begin

fun q19_six_phase :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "q19_six_phase s 0 = s"
| "q19_six_phase s (Suc n) = (2 * q19_six_phase s n) mod 18"

lemma q19_six_phase_closed:
  assumes "(s::nat) \<in> {2,4,8,10,14,16}"
  shows "q19_six_phase s n \<in> {2,4,8,10,14,16}"
  using assms by (induction n) auto

lemma q19_six_phase_complement_step:
  assumes "(s::nat) \<in> {2,4,8,10,14,16}"
  shows "(2 * (18 - s)) mod 18 = 18 - ((2 * s) mod 18)"
  using assms by auto

lemma q19_six_phase_complement:
  assumes "s \<in> {2,4,8,10,14,16}"
  shows "q19_six_phase (18-s) n = 18-q19_six_phase s n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have phase: "q19_six_phase s n \<in> {2,4,8,10,14,16}"
    by (rule q19_six_phase_closed[OF assms])
  show ?case using Suc q19_six_phase_complement_step[OF phase] by simp
qed

text \<open>Intended induction: an authenticated non-EQ interval loses one
cell at each end on every physical tick, regardless of the actual birth bit.
The conclusion is about the real source orbit, not an assumed width clock.\<close>

theorem q19_six_phase_erosion:
  assumes valid: "valid_pair source"
      and phase: "s \<in> {2,4,8,10,14,16}"
      and upper: "hi \<le> length source"
      and width: "lo + 2*n < hi"
      and uniform: "\<And>i. lo \<le> i \<Longrightarrow> i < hi \<Longrightarrow> source ! i = s"
  shows "\<forall>i. lo+n \<le> i \<and> i+n < hi \<longrightarrow>
    run step n source ! i = q19_six_phase s n"
  using valid phase upper width uniform
proof (induction n arbitrary: source lo hi s)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?row = "run step n source"
  let ?phase = "q19_six_phase s n"
  have validrow: "valid_pair ?row" by (rule valid_pair_run[OF Suc.prems(1)])
  have phaserow: "?phase \<in> {2,4,8,10,14,16}"
    by (rule q19_six_phase_closed[OF Suc.prems(2)])
  have upperrow: "hi - n \<le> length ?row"
    using reverse_add_run_width_bounds[of source n] Suc.prems(3) by arith
  have widthrow: "lo + n + 2 < hi - n" using Suc.prems(4) by arith
  have earlier: "\<forall>i. lo+n \<le> i \<and> i+n < hi \<longrightarrow> ?row ! i = ?phase"
    by (rule Suc.IH[OF Suc.prems(1-3)]) (use Suc.prems in auto)
  have uniformrow: "?row ! i = ?phase" if "lo+n \<le> i" "i < hi-n" for i
    using earlier that by auto
  have next_row: "\<forall>i. lo+n+1 \<le> i \<and> i+1 < hi-n \<longrightarrow>
      step ?row ! i = (2 * ?phase) mod 18"
    by (rule q19_six_phase_one_tick_interval[OF validrow phaserow upperrow widthrow uniformrow])
  have commutes: "run step (Suc n) source = step ?row"
    using run_commutes_with_step[of n source] by simp
  show ?case using next_row commutes by auto
qed

ML \<open>
  val checked = @{thms q19_six_phase_closed q19_six_phase_complement
    q19_six_phase_erosion};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 erosion induction depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Q19 erosion induction" else ();
\<close>

end
