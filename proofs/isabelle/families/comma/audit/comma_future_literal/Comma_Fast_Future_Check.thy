theory Comma_Fast_Future_Check
  imports Comma_Fast_Control.Comma_Fast_Control
    Comma_Total_Macro.Comma_Total_Macro Comma_Cylinder.Comma_Checked_Ranks
begin

text \<open>The retained boundary adapter uses bounded sector control. The outer
 bound counts decade crossings, never literal edges, and a failed computation
 is rejected.\<close>

fun comma_fast_boundary_run ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow>
    comma_finite_outcome option" where
  "comma_fast_boundary_run 0 r source = None"
| "comma_fast_boundary_run (Suc rounds) r source =
    (case comma_fast_round_aux 9 r source of
       Comma_Round_Cross target \<Rightarrow> comma_fast_boundary_run rounds r target
     | Comma_Round_Fork a d \<Rightarrow> Some (Comma_Fork_At a d)
     | Comma_Round_Landmine d \<Rightarrow> Some (Comma_Landmine_At d)
     | Comma_Round_Invalid \<Rightarrow> None)"

lemma comma_fast_boundary_run_sound:
  assumes valid: "comma_round_admitted source"
    and computed: "comma_fast_boundary_run rounds r source = Some outcome"
  shows "\<exists>fuel. comma_finite_run fuel (r mod 924) source = Some outcome"
  using valid computed
proof (induction rounds arbitrary: source outcome)
  case 0
  then show ?case by simp
next
  case (Suc rounds)
  obtain n t event where close: "comma_round_close r source = (n,t,event)"
    by (cases "comma_round_close r source") auto
  have budget: "Suc (9-comma_sector_number source) \<le> 9"
    using Suc.prems(1) by (cases source) auto
  have fast: "comma_fast_round_aux 9 r source = event"
    using comma_fast_round_aux_correct[OF Suc.prems(1) budget, of r] close
    by simp
  show ?case
  proof (cases event)
    case (Comma_Round_Cross target)
    have prefix: "comma_round_prefix_steps (Suc n) r source target"
      by (rule comma_round_close_cross_prefix) (use close Comma_Round_Cross in simp)
    have admitted: "comma_round_admitted target"
      by (rule comma_round_prefix_admitted[OF prefix Suc.prems(1)])
    have tail: "comma_fast_boundary_run rounds r target = Some outcome"
      using Suc.prems(2) fast Comma_Round_Cross by simp
    obtain fuel where run: "comma_finite_run fuel (r mod 924) target = Some outcome"
      using Suc.IH[OF admitted tail] by blast
    have "comma_finite_run (Suc n + fuel) (r mod 924) source = Some outcome"
      using comma_round_prefix_finite_run[OF prefix, of fuel] run by simp
    then show ?thesis by blast
  next
    case (Comma_Round_Fork a d)
    have outcome: "outcome = Comma_Fork_At a d"
      using Suc.prems(2) fast Comma_Round_Fork by simp
    have "comma_finite_run (Suc n) (r mod 924) source = Some outcome"
      by (simp only: outcome; rule comma_round_close_fork_finite_run)
        (use close Comma_Round_Fork in simp)
    then show ?thesis by blast
  next
    case (Comma_Round_Landmine d)
    have outcome: "outcome = Comma_Landmine_At d"
      using Suc.prems(2) fast Comma_Round_Landmine by simp
    have "comma_finite_run (Suc n) (r mod 924) source = Some outcome"
      by (simp only: outcome; rule comma_round_close_landmine_finite_run)
        (use close Comma_Round_Landmine in simp)
    then show ?thesis by blast
  next
    case Comma_Round_Invalid
    then show ?thesis using Suc.prems(2) fast by simp
  qed
qed

definition comma_fast_boundary_macro ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow> comma_finite_outcome option" where
  "comma_fast_boundary_macro rounds q =
    (if comma_boundary_valid q then
      comma_fast_boundary_run rounds (snd (snd q)) (comma_finite_initial q)
     else None)"

lemma comma_fast_boundary_macro_sound:
  assumes computed: "comma_fast_boundary_macro rounds q = Some outcome"
  shows "\<exists>fuel. comma_finite_macro fuel q = Some outcome"
proof -
  obtain kind a r where q: "q = (kind,a,r)" by (cases q) auto
  have valid: "comma_boundary_valid q"
    and run: "comma_fast_boundary_run rounds r (comma_finite_initial q) = Some outcome"
    using computed by (auto simp: comma_fast_boundary_macro_def q split: if_splits)
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    and phase: "r mod 924 = r"
    using valid by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)+
  obtain fuel where result: "comma_finite_run fuel r (comma_finite_initial q) = Some outcome"
    using comma_fast_boundary_run_sound[OF admitted run] phase by auto
  have "comma_finite_macro fuel q = Some outcome"
    using result valid by (simp add: comma_finite_macro_def q)
  then show ?thesis by blast
qed

corollary comma_fast_boundary_macro_total:
  assumes "comma_fast_boundary_macro rounds q = Some outcome"
  shows "comma_macro_defined q" "comma_total_macro q = outcome"
proof -
  obtain fuel where run: "comma_finite_macro fuel q = Some outcome"
    using comma_fast_boundary_macro_sound[OF assms] by blast
  show "comma_macro_defined q"
    using run by (auto simp: comma_macro_defined_def)
  show "comma_total_macro q = outcome"
    by (rule comma_total_macro_agrees[OF run])
qed

text \<open>No concrete certificate is asserted in this preparation theory.
 In particular, the 14470/314 partition, 314-step cycle, +924 exponent
 transport and positive literal return weight remain separate proof gates.\<close>

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_fast_boundary_run_sound comma_fast_boundary_macro_sound
      comma_fast_boundary_macro_total})
    then () else error "Comma future checker depends on an oracle";
\<close>
end
