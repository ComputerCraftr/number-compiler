theory Five_Reverse_Physical_Ordered_Action
  imports Five_Reverse_Physical_Ordered_Inlet.Five_Reverse_Physical_Ordered_Inlet
    Five_Reverse.Five_Reverse_Window_Consumer
begin

text \<open>The guarded action below consumes the actual physical inlet.  It
certifies one admitted source step; a subsequent inlet is reissued from the
new source by five_physical_reissued_inlet.\<close>

lemma five_physical_source_head_bounds:
  fixes source h :: nat
  assumes width: "decimal_digit_count source = 3+h"
  shows "100 \<le> source div 10^h" "source div 10^h \<le> 999"
proof -
  have positive: "0 < source"
  proof (cases "source = 0")
    case True
    have "decimal_digit_count source = 1" using True by (simp add: decimal_digit_count.simps)
    then show ?thesis using width by arith
  next
    case False
    then show ?thesis by simp
  qed
  have lower: "100*10^h \<le> source"
    using ten_power_digit_count_predecessor_le[OF positive] width
    by (simp add: power_add)
  have upper: "source < 1000*10^h"
    using decimal_source_below_digit_power[of source] width by (simp add: power_add)
  have low: "(100*10^h) div 10^h \<le> source div 10^h"
    by (rule div_le_mono[OF lower])
  show "100 \<le> source div 10^h" using low by simp
  have "source div 10^h < 1000"
    using upper by (simp add: div_less_iff_less_mult mult.commute)
  then show "source div 10^h \<le> 999" by arith
qed

theorem five_physical_guarded_action:
  fixes source h :: nat
  assumes width: "decimal_digit_count source = 3+h"
    and admitted: "100 \<le> 5*decimal_reverse_block3 (source mod 1000) +
      five_physical_ordered_inlet source h"
  defines "raw \<equiv> 5*decimal_reverse_block3 (source mod 1000) +
      five_physical_ordered_inlet source h"
  defines "growth \<equiv> if 1000 \<le> raw then 1 else 0"
  shows "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    and "five_reverse_guarded_border_action (source div 10^h) (source mod 1000)
      (five_physical_ordered_inlet source h) =
      Some ((five_reverse_step source div 10^(h+growth), five_reverse_step source mod 1000), growth)"
proof -
  let ?target = "five_reverse_step source"
  let ?inlet = "five_physical_ordered_inlet source h"
  have head: "100 \<le> source div 10^h" "source div 10^h \<le> 999"
    by (rule five_physical_source_head_bounds[OF width])+
  have inlet: "?inlet < 5" and quotient: "?target div 10^h = raw"
    and low: "?target mod 1000 = (5*decimal_reverse_block3 (source div 10^h)) mod 1000"
    using five_physical_two_face_inlet[OF width]
    unfolding raw_def by simp_all
  have three: "decimal_reverse_block3 (source mod 1000) = five_fixed_reverse 3 (source mod 1000)"
    using five_fixed_reverse_low_three[where n="source mod 1000" and h=0] by simp
  have rev_bound: "decimal_reverse_block3 (source mod 1000) < 1000"
    unfolding three using five_fixed_reverse_bound[where w=3 and n="source mod 1000"] by simp
  have raw_lower: "100 \<le> raw" using admitted unfolding raw_def .
  have raw_upper: "raw < 10000" using rev_bound inlet unfolding raw_def by linarith
  have raw_positive: "0 < raw" using raw_lower by arith
  have rem: "?target mod 10^h < 10^h" by simp
  have split: "?target = raw*10^h + ?target mod 10^h"
    using div_mult_mod_eq[of ?target "10^h"] quotient by (simp only: mult.commute)
  have count_raw: "decimal_digit_count raw = 3+growth"
  proof (cases "1000 \<le> raw")
    case True
    have "decimal_digit_count raw = 4"
      using five_decimal_count_between_powers[where n=raw and k=3] True raw_upper by simp
    then show ?thesis using True unfolding growth_def by simp
  next
    case False
    have "decimal_digit_count raw = 3"
      using five_decimal_count_between_powers[where n=raw and k=2] raw_lower False by simp
    then show ?thesis using False unfolding growth_def by simp
  qed
  have target_width: "decimal_digit_count ?target = decimal_digit_count raw+h"
    by (subst split, rule five_prefix_positive_high_width[OF raw_positive rem])
  show "decimal_digit_count ?target = 3+h+growth" using target_width count_raw by arith
  have target_head: "?target div 10^(h+growth) = (if 1000 \<le> raw then raw div 10 else raw)"
    using quotient unfolding growth_def by (auto simp: power_add div_mult2_eq)
  have low_bound: "source mod 1000 \<le> 999" using mod_less_divisor[of 1000 source] by arith
  have inlet_bound: "?inlet \<le> 4" using inlet by arith
  show "five_reverse_guarded_border_action (source div 10^h) (source mod 1000) ?inlet =
      Some ((?target div 10^(h+growth), ?target mod 1000), growth)"
    using head low_bound inlet_bound raw_lower target_head low unfolding five_reverse_guarded_border_action_def
      growth_def raw_def by (simp add: Let_def)
qed

ML \<open>
  val checked = @{thms five_physical_source_head_bounds five_physical_guarded_action};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical guarded action";
\<close>
end
