theory Five_Reverse_Physical_Ordered_Two_Steps
  imports Five_Reverse_Physical_Ordered_Action.Five_Reverse_Physical_Ordered_Action
    Five_Reverse_Odd_Head_Width.Five_Reverse_Odd_Head_Width
begin

text \<open>Both ports below come from their respective physical sources. The
odd leading digit guarantees the second admission; no repeating action,
exterior carry, or future source is inferred.\<close>

lemma five_physical_units_force_growth:
  assumes "2 \<le> source mod 10"
  shows "1000 \<le> 5 * decimal_reverse_block3 (source mod 1000)"
proof -
  have units: "(source mod 1000) mod 10 = source mod 10"
    by (simp add: mod_mod_cancel)
  have bound: "200 \<le> (source mod 10) * 100"
    using mult_le_mono1[OF assms, of 100] by simp
  have block: "200 \<le> decimal_reverse_block3 (source mod 1000)"
    unfolding decimal_reverse_block3_def units
    by (rule order_trans[OF order_trans[OF bound le_add1] le_add1])
  show ?thesis using mult_le_mono2[OF block, of 5] by simp
qed

theorem five_physical_two_growing_actions:
  fixes source h digit :: nat
  assumes width: "decimal_digit_count source = 3+h"
    and clearance: "4 \<le> h"
    and units: "2 \<le> source mod 10"
    and digit: "0 < digit" "digit < 10" "odd digit"
    and leading: "digit*10^(2+h) \<le> source" "source < (digit+1)*10^(2+h)"
  defines "middle \<equiv> five_reverse_step source"
  defines "target \<equiv> five_reverse_step middle"
  defines "first_inlet \<equiv> five_physical_ordered_inlet source h"
  defines "second_inlet \<equiv> five_physical_ordered_inlet middle (h+1)"
  shows "first_inlet < 5" "second_inlet < 5"
    "decimal_digit_count middle = 3+(h+1)"
    "decimal_digit_count target = 3+(h+2)"
    "4 \<le> h \<and> 4 \<le> h+1 \<and> 4 \<le> h+2"
    "source mod 10 \<noteq> 0 \<and> middle mod 10 = 5"
    "five_ordered_two_inlets (source div 10^h) (source mod 1000) first_inlet second_inlet =
      Some ((target div 10^(h+2), target mod 1000), (1,1))"
proof -
  let ?raw1 = "5*decimal_reverse_block3 (source mod 1000)+five_physical_ordered_inlet source h"
  have grow1: "1000 \<le> ?raw1" using five_physical_units_force_growth[OF units] by arith
  have admit1: "100 \<le> ?raw1" using grow1 by arith
  have width1: "decimal_digit_count middle = 3+(h+1)"
    using five_physical_guarded_action(1)[OF width admit1] grow1 unfolding middle_def by simp
  have action1: "five_reverse_guarded_border_action (source div 10^h) (source mod 1000) first_inlet =
      Some ((middle div 10^(h+1), middle mod 1000), 1)"
    using five_physical_guarded_action(2)[OF width admit1] grow1
    unfolding middle_def first_inlet_def by simp
  have last: "middle mod 10 = 5"
    using five_odd_head_next_growth(1)[OF digit leading] unfolding middle_def .
  have units2: "2 \<le> middle mod 10" using last by simp
  let ?raw2 = "5*decimal_reverse_block3 (middle mod 1000)+five_physical_ordered_inlet middle (h+1)"
  have grow2: "1000 \<le> ?raw2" using five_physical_units_force_growth[OF units2] by arith
  have admit2: "100 \<le> ?raw2" using grow2 by arith
  have action2: "five_reverse_guarded_border_action (middle div 10^(h+1)) (middle mod 1000) second_inlet =
      Some ((target div 10^(h+2), target mod 1000), 1)"
    using five_physical_guarded_action(2)[OF width1 admit2] grow2
    unfolding target_def second_inlet_def by (simp add: add.assoc)
  have width2: "decimal_digit_count target = 3+(h+2)"
    using five_physical_guarded_action(1)[OF width1 admit2] grow2
    unfolding target_def by (simp add: add.assoc)
  show "first_inlet < 5" "second_inlet < 5"
    using five_physical_two_face_inlet(1)[OF width] five_physical_two_face_inlet(1)[OF width1]
    unfolding first_inlet_def second_inlet_def by simp_all
  show "decimal_digit_count middle = 3+(h+1)" by (rule width1)
  show "decimal_digit_count target = 3+(h+2)" by (rule width2)
  show "4 \<le> h \<and> 4 \<le> h+1 \<and> 4 \<le> h+2" using clearance by arith
  show "source mod 10 \<noteq> 0 \<and> middle mod 10 = 5" using units last by arith
  show "five_ordered_two_inlets (source div 10^h) (source mod 1000) first_inlet second_inlet =
      Some ((target div 10^(h+2), target mod 1000), (1,1))"
    unfolding five_ordered_two_inlets_def by (simp only: action1 action2 option.case map_option_case prod.case)
qed

text \<open>First admission alone does not establish a second admission.\<close>
lemma five_physical_first_admission_not_second:
  "decimal_digit_count (200001::nat) = 3+3"
  "five_reverse_step 200001 = 500010"
  "5*decimal_reverse_block3 (200001 mod 1000) + five_physical_ordered_inlet 200001 3 = 500"
  "5*decimal_reverse_block3 (500010 mod 1000) + five_physical_ordered_inlet 500010 3 = 50"
  using five_fixed_reverse_low_three[where n=200 and h=0]
    five_fixed_reverse_low_three[where n=500 and h=0]
  by (simp_all add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps
      decimal_reverse_block3_def five_physical_ordered_inlet_def)

ML \<open>
  val checked = @{thms five_physical_units_force_growth five_physical_two_growing_actions
    five_physical_first_admission_not_second};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical ordered two-step";
\<close>
end
