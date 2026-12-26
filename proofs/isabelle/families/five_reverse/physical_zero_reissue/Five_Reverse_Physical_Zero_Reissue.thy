theory Five_Reverse_Physical_Zero_Reissue
  imports Five_Reverse_Physical_Ordered_Action.Five_Reverse_Physical_Ordered_Action
begin

text \<open>The source supplies the exposed fourth digit, the normalized
physical value and its actual inlet. This is one physical step, not a
repeatable action or an executable port refinement.\<close>

theorem five_physical_zero_reissue:
  fixes source n h :: nat
  assumes source: "source = 10*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
  defines "inlet \<equiv> five_physical_ordered_inlet n h"
    and "growth \<equiv> if 2 \<le> n mod 10 then 1 else 0"
  shows "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    "inlet < 5"
    "(source div 1000) mod 10 < 10"
    "source div 10^(h+1) = n div 10^h"
    "five_reverse_step source = five_reverse_step n"
    "decimal_digit_count source = 4+h"
    "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    "4 \<le> h \<and> 4 \<le> h+growth"
    "source mod 45 = (10*(n mod 45)) mod 45"
    "five_reverse_step source mod 45 = five_reverse_step n mod 45"
    "five_reverse_guarded_border_action (n div 10^h)
       ((source mod 1000) div 10 + 100*((source div 1000) mod 10)) inlet =
      Some ((five_reverse_step source div 10^(h+growth), five_reverse_step source mod 1000), growth)"
proof -
  note reblock = five_one_zero_reblock[OF source positive normalized]
  note physical = five_stripped_source_inlet[OF source positive normalized width clearance]
  have inlet: "inlet < 5" using physical(2)
    unfolding inlet_def five_physical_ordered_inlet_def by simp
  have units: "1 \<le> n mod 10" using normalized by (cases "n mod 10") simp_all
  have block: "100 \<le> decimal_reverse_block3 (n mod 1000)"
  proof -
    have unit: "(n mod 1000) mod 10 = n mod 10" by (simp add: mod_mod_cancel)
    have lower: "100 \<le> (n mod 10)*100"
      using mult_le_mono1[OF units, of 100] by simp
    have face: "(n mod 10)*100 \<le> decimal_reverse_block3 (n mod 1000)"
      unfolding decimal_reverse_block3_def by (simp only: unit; simp)
    show ?thesis by (rule order_trans[OF lower face])
  qed
  let ?raw = "5*decimal_reverse_block3 (n mod 1000)+five_physical_ordered_inlet n h"
  have five: "500 \<le> 5*decimal_reverse_block3 (n mod 1000)"
    using mult_le_mono1[OF block, of 5] by simp
  have hundred: "100 \<le> 5*decimal_reverse_block3 (n mod 1000)"
    by (rule order_trans[of _ 500]) (use five in simp_all)
  have admitted: "100 \<le> ?raw" by (rule order_trans[OF hundred le_add1])
  note action = five_physical_guarded_action[OF width admitted]
  have normalized_width: "decimal_digit_count (five_reverse_step n) = 3+h+growth"
    using physical(4) reblock(4) unfolding growth_def by (cases "2 \<le> n mod 10") simp_all
  have width_compare: "3+h+(if 1000 \<le> ?raw then 1 else 0) = 3+h+growth"
    using action(1) normalized_width by simp
  have actual_growth: "(if 1000 \<le> ?raw then 1 else 0) = growth"
    using width_compare by simp
  have guarded: "five_reverse_guarded_border_action (n div 10^h) (n mod 1000) inlet =
      Some ((five_reverse_step n div 10^(h+growth), five_reverse_step n mod 1000), growth)"
    using action(2) actual_growth unfolding inlet_def by simp
  have source_count: "decimal_digit_count source = Suc (decimal_digit_count n)"
  proof -
    have large: "\<not> 10*n < 10" using positive by arith
    have quotient: "(10*n) div 10 = n" by simp
    have "decimal_digit_count (10*n) = Suc (decimal_digit_count n)"
      by (subst decimal_digit_count.simps, simp only: large if_False quotient)
    then show ?thesis unfolding source .
  qed
  show "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    by (rule reblock(3))
  show "inlet < 5" by (rule inlet)
  show "(source div 1000) mod 10 < 10" by simp
  show "source div 10^(h+1) = n div 10^h"
    unfolding source by (simp add: power_add mult.commute)
  show "five_reverse_step source = five_reverse_step n" by (rule reblock(4))
  show "decimal_digit_count source = 4+h" using source_count width by simp
  show "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    using normalized_width reblock(4) by simp
  show "4 \<le> h \<and> 4 \<le> h+growth" using clearance by arith
  show "source mod 45 = (10*(n mod 45)) mod 45"
    unfolding source by (rule mod_mult_right_eq[symmetric])
  show "five_reverse_step source mod 45 = five_reverse_step n mod 45"
    using reblock(4) by simp
  show "five_reverse_guarded_border_action (n div 10^h)
       ((source mod 1000) div 10 + 100*((source div 1000) mod 10)) inlet =
      Some ((five_reverse_step source div 10^(h+growth), five_reverse_step source mod 1000), growth)"
    using guarded reblock(3,4) by simp
qed

lemma five_fixed_reverse_at_width:
  assumes "decimal_digit_count n = w"
  shows "five_fixed_reverse w n = decimal_reverse n"
  using five_fixed_reverse_decimal[of n] by (simp only: assms)

lemma five_physical_zero_reissue_raw70_control:
  "(3165250410::nat) = 10*316525041"
  "decimal_digit_count (316525041::nat) = 3+6"
  "(316525041::nat) mod 10 \<noteq> 0"
  "(3165250410::nat) mod 1000 div 10 + 100*((3165250410 div 1000) mod 10) = 41"
  "five_physical_ordered_inlet 316525041 6 = 2"
  "five_reverse_step 3165250410 = 702628065"
  "five_reverse_guarded_border_action 316 41 2 = Some ((702,65),0)"
proof -
  have count: "decimal_digit_count (316525::nat) = 6"
    by (simp add: decimal_digit_count.simps)
  have reversed: "five_fixed_reverse 6 316525 = 525613"
    unfolding five_fixed_reverse_at_width[OF count]
    by (simp add: decimal_reverse.simps decimal_digit_count.simps)
  show "(3165250410::nat) = 10*316525041"
    "decimal_digit_count (316525041::nat) = 3+6"
    "(316525041::nat) mod 10 \<noteq> 0"
    "(3165250410::nat) mod 1000 div 10 + 100*((3165250410 div 1000) mod 10) = 41"
    "five_physical_ordered_inlet 316525041 6 = 2"
    "five_reverse_step 3165250410 = 702628065"
    "five_reverse_guarded_border_action 316 41 2 = Some ((702,65),0)"
    by (simp_all add: decimal_digit_count.simps five_physical_ordered_inlet_def reversed
        five_reverse_step_def decimal_reverse.simps
        five_reverse_guarded_border_action_def decimal_reverse_block3_def Let_def)
qed

ML \<open>
  val checked = @{thms five_physical_zero_reissue five_physical_zero_reissue_raw70_control};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical zero reissue";
\<close>
end
