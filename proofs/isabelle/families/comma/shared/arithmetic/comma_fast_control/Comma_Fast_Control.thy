theory Comma_Fast_Control
  imports Comma_Fast_Sector.Comma_Fast_Sector
begin

fun comma_fast_round_aux :: "nat \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_round_result" where
  "comma_fast_round_aux 0 r source=Comma_Round_Invalid"
| "comma_fast_round_aux (Suc fuel) r source=
    (case comma_fast_sector r source of (n,t) \<Rightarrow>
      case comma_fast_step (r mod 924) t of
        Comma_Next target \<Rightarrow>
          if comma_round_crossing t target then Comma_Round_Cross target
          else comma_fast_round_aux fuel r target
      | Comma_Fork a d \<Rightarrow> Comma_Round_Fork a d
      | Comma_Landmine d \<Rightarrow> Comma_Round_Landmine d
      | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"

lemma comma_fast_round_aux_correct:
  assumes valid: "comma_round_admitted source"
    and enough: "Suc (9-comma_sector_number source)\<le>fuel"
  shows "comma_fast_round_aux fuel r source = snd (snd (comma_round_close r source))"
  using valid enough
proof (induction fuel arbitrary: source)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  obtain n t where sector: "comma_sector_control r source=(n,t)"
    by (cases "comma_sector_control r source") auto
  have fast: "comma_fast_sector r source=(n,t)"
    using comma_fast_sector_refines[OF Suc.prems(1), of r] sector by simp
  have admitted: "comma_round_admitted t"
    by (rule comma_sector_control_admitted[OF Suc.prems(1) sector])
  note expand = comma_sector_control_expand[OF sector]
  note terminal = comma_round_close.simps[of r t]
  show ?case
  proof (cases "comma_finite_step (r mod 924) t")
    case (Comma_Next target)
    show ?thesis
    proof (cases "comma_round_crossing t target")
      case True
      show ?thesis using expand terminal
        by (simp only: comma_fast_round_aux.simps fast prod.case
          comma_fast_step_correct Comma_Next comma_finite_move.case True if_True snd_conv)
    next
      case False
      have target: "comma_round_admitted target"
        by (rule comma_round_next_admitted[OF admitted Comma_Next])
      have decrease: "Suc (9-comma_sector_number target)\<le>9-comma_sector_number source"
        by (rule comma_sector_call_budget[OF sector Comma_Next False])
      have enough: "Suc (9-comma_sector_number target)\<le>fuel"
        using decrease Suc.prems(2) by arith
      have ih: "comma_fast_round_aux fuel r target=snd(snd(comma_round_close r target))"
        by (rule Suc.IH[OF target enough])
      obtain k u event where tail: "comma_round_close r target=(k,u,event)"
        by (cases "comma_round_close r target") auto
      show ?thesis using expand terminal
        by (simp only: comma_fast_round_aux.simps fast prod.case comma_fast_step_correct
          Comma_Next comma_finite_move.case False if_False ih tail Let_def snd_conv)
    qed
  qed (use expand terminal fast in
    \<open>auto simp only: comma_fast_round_aux.simps comma_fast_step_correct
      prod.case comma_finite_move.case snd_conv\<close>)
qed

text \<open>Offset belongs to the occurrence, not the local round action.
Normalize it into the phase before evaluation, then restore the exact result.\<close>

lemma comma_fast_entry_round_phase_normalized:
  assumes "1\<le>f" "f\<le>9" "x\<le>98"
  shows "comma_fast_round_aux 9 r (Comma_Entry f d x)=
    comma_shift_round_result d
      (comma_fast_round_aux 9 ((r+d) mod 924) (Comma_Entry f 0 x))"
proof -
  have left: "comma_fast_round_aux 9 r (Comma_Entry f d x)=
      snd (snd (comma_round_close r (Comma_Entry f d x)))"
    by (rule comma_fast_round_aux_correct) (use assms in auto)
  have right: "comma_fast_round_aux 9 ((r+d) mod 924) (Comma_Entry f 0 x)=
      snd (snd (comma_round_close ((r+d) mod 924) (Comma_Entry f 0 x)))"
    by (rule comma_fast_round_aux_correct) (use assms in auto)
  obtain n t result where canonical:
    "comma_round_close ((r+d) mod 924) (Comma_Entry f 0 x)=(n,t,result)"
    by (cases "comma_round_close ((r+d) mod 924) (Comma_Entry f 0 x)") auto
  have transported: "comma_round_close r (Comma_Entry f d x)=
      (n,comma_shift_position d t,comma_shift_round_result d result)"
    using comma_round_close_phase_normalized[of r f d x]
    by (simp only: canonical comma_shift_round_close_def prod.case)
  show ?thesis by (simp only: left right transported canonical snd_conv)
qed

fun comma_fast_decade_control :: "comma_decade_state \<Rightarrow> comma_decade_outcome" where
  "comma_fast_decade_control (Comma_Decade r x)=
    comma_decade_decode r (comma_fast_round_aux 9 r (Comma_Entry 1 0 x))"

theorem comma_fast_decade_control_correct:
  assumes valid: "comma_decade_admitted s"
  shows "comma_fast_decade_control s=comma_decade_control s"
proof (cases s)
  case (Comma_Decade r x)
  have entry: "comma_round_admitted (Comma_Entry 1 0 x)"
    using valid by (simp add: Comma_Decade)
  have result: "comma_fast_round_aux 9 r (Comma_Entry 1 0 x)=
    snd(snd(comma_round_close r (Comma_Entry 1 0 x)))"
    by (rule comma_fast_round_aux_correct[OF entry]) simp
  obtain n t event where close: "comma_round_close r (Comma_Entry 1 0 x)=(n,t,event)"
    by (cases "comma_round_close r (Comma_Entry 1 0 x)") auto
  show ?thesis
    by (simp only: Comma_Decade comma_fast_decade_control.simps result
      comma_decade_control.simps close prod.case snd_conv)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_fast_entry_round_phase_normalized comma_fast_step_correct comma_fast_sector_target_correct comma_fast_sector_refines
      comma_fast_round_aux_correct comma_fast_decade_control_correct})
    then () else error "Fast comma control depends on an oracle";
\<close>
end
