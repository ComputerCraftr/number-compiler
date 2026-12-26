theory Five_Reverse_Physical_Ordered_Inlet
  imports Five_Reverse_Physical_Prefix_Second_Step.Five_Reverse_Physical_Prefix_Second_Step
    Five_Reverse_Zero_Strip_Inlet.Five_Reverse_Zero_Strip_Inlet
begin

text \<open>The inlet is derived from the current physical value.  In
particular the next physical value must issue a new inlet; no repeating
inlet or executable port authority is inferred.\<close>

definition five_physical_ordered_inlet :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_physical_ordered_inlet value h =
    (5 * five_fixed_reverse h (value div 1000)) div 10^h"

theorem five_physical_two_face_inlet:
  fixes value h :: nat
  assumes width: "decimal_digit_count value = 3+h"
  defines "head \<equiv> value div 10^h" and "tail \<equiv> value mod 1000"
    and "inlet \<equiv> five_physical_ordered_inlet value h"
  shows "inlet < 5"
    "five_reverse_step value div 10^h = 5*decimal_reverse_block3 tail+inlet"
    "five_reverse_step value mod 1000 = (5*decimal_reverse_block3 head) mod 1000"
proof -
  let ?rest = "five_fixed_reverse h (value div 1000)"
  have rest: "?rest < 10^h" by (rule five_fixed_reverse_bound)
  have reverse: "decimal_reverse value = decimal_reverse_block3 tail*10^h+?rest"
    using five_fixed_reverse_low_three[where n=value and h=h]
      five_fixed_reverse_decimal[of value] width
    unfolding tail_def by (simp only: five_block3_low_tail)
  have inlet: "inlet < 5"
    unfolding inlet_def five_physical_ordered_inlet_def
    using mult_strict_left_mono[OF rest, of 5] by (simp add: div_less_iff_less_mult)
  show "inlet < 5" by (rule inlet)
  have product: "five_reverse_step value =
      (5*decimal_reverse_block3 tail)*10^h + 5*?rest"
    unfolding five_reverse_step_def reverse by (simp only: algebra_simps)
  show "five_reverse_step value div 10^h = 5*decimal_reverse_block3 tail+inlet"
    unfolding product inlet_def five_physical_ordered_inlet_def by simp
  let ?lo = "value mod 10^h"
  have lo: "?lo < 10^h" by simp
  have split: "value = head*10^h+?lo"
    using div_mult_mod_eq[of value "10^h"] unfolding head_def by (simp add: mult.commute)
  have three: "five_fixed_reverse 3 head = decimal_reverse_block3 head"
    using five_fixed_reverse_low_three[where n=head and h=0] by simp
  have fixed: "decimal_reverse value = five_fixed_reverse (3+h) value"
    using five_fixed_reverse_decimal[of value] width by simp
  have transported: "five_fixed_reverse (3+h) value =
      five_fixed_reverse (3+h) (head*10^h+?lo)"
    by (rule arg_cong[OF split])
  have blocks: "five_fixed_reverse (3+h) (head*10^h+?lo) =
      10^3 * five_fixed_reverse h ?lo + five_fixed_reverse 3 head"
    by (rule five_fixed_reverse_low_block[OF lo])
  have reverse_low: "decimal_reverse value = 1000*five_fixed_reverse h ?lo + decimal_reverse_block3 head"
  proof -
    have "decimal_reverse value =
        10^3 * five_fixed_reverse h ?lo + five_fixed_reverse 3 head"
      by (rule trans[OF fixed trans[OF transported blocks]])
    then show ?thesis by (simp only: three; simp)
  qed
  show "five_reverse_step value mod 1000 = (5*decimal_reverse_block3 head) mod 1000"
    unfolding five_reverse_step_def reverse_low by (simp add: algebra_simps)
qed

theorem five_physical_reissued_inlet:
  fixes value h next_h :: nat
  assumes first_width: "decimal_digit_count value = 3+h"
    and next_width: "decimal_digit_count (five_reverse_step value) = 3+next_h"
  defines "first_inlet \<equiv> five_physical_ordered_inlet value h"
    and "next_inlet \<equiv> five_physical_ordered_inlet (five_reverse_step value) next_h"
  shows "first_inlet < 5" "next_inlet < 5"
    "five_reverse_step value div 10^h =
      5*decimal_reverse_block3 (value mod 1000)+first_inlet"
    "five_reverse_step (five_reverse_step value) div 10^next_h =
      5*decimal_reverse_block3 (five_reverse_step value mod 1000)+next_inlet"
    "five_reverse_step (five_reverse_step value) mod 1000 =
      (5*decimal_reverse_block3 (five_reverse_step value div 10^next_h)) mod 1000"
  using five_physical_two_face_inlet[OF first_width] five_physical_two_face_inlet[OF next_width]
  unfolding first_inlet_def next_inlet_def by simp_all

ML \<open>
  val checked = @{thms five_physical_ordered_inlet_def five_physical_two_face_inlet
    five_physical_reissued_inlet};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical ordered inlet";
\<close>
end
