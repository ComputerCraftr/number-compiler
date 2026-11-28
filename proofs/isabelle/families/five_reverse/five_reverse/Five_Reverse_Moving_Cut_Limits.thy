theory Five_Reverse_Moving_Cut_Limits
  imports Five_Reverse_Digit_Field Five_Reverse_Reflected_H
begin

text \<open>
The physical three-place field uses a normalized two-digit suffix.  The
mod-225 field alone cannot select that suffix or its mod-1125 lift.  The
second result records the precise cutoff and charged work in the existing
bounded H evaluator; it does not assert that the first larger precision is
nonzero, nor does it prove a global lower bound for other algorithms.
\<close>

theorem five_field_third_place_needs_source:
  "five_digit_field (five_reverse_orbit 1 2) mod 225 =
    five_digit_field (five_reverse_orbit 1 11) mod 225 \<and>
   five_digit_field (five_reverse_orbit 1 2) mod 1125 = 50 \<and>
   five_digit_field (five_reverse_orbit 1 11) mod 1125 = 275"
  by (simp add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps
      five_digit_field_equation five_digit_block_width_def)

theorem five_h_9967_cutoff_and_checked_work:
  fixes k source :: nat
  shows "(k \<le> 2491 \<longrightarrow>
      five_reflected_H_iter 4983 source mod 10^k = 0) \<and>
    (2*k > 4983 \<longrightarrow> 4983*k \<ge> 12417636)"
proof
  show "k \<le> 2491 \<longrightarrow>
      five_reflected_H_iter 4983 source mod 10^k = 0"
    by (intro impI; rule five_reflected_H_iter_cutoff; linarith)
  show "2*k > 4983 \<longrightarrow> 4983*k \<ge> 12417636"
    by linarith
qed

lemma five_reverse_units_from_head:
  fixes x k digit :: nat
  assumes positive: "0 < digit" and decimal: "digit < 10"
    and bounds: "digit * 10^k \<le> x" "x < (digit + 1) * 10^k"
  shows "decimal_reverse x mod 10 = digit"
  using bounds
proof (induction k arbitrary: x)
  case 0
  have exact: "x = digit" using "0.prems" by (simp; arith)
  show ?case using exact decimal by (simp add: decimal_reverse.simps)
next
  case (Suc k)
  have scaled: "digit * 10^k * 10 \<le> x"
    using Suc.prems(1) by (simp add: power_Suc ac_simps)
  have lo: "digit * 10^k \<le> x div 10"
    using div_le_mono[OF scaled, of 10] by simp
  have hi: "x div 10 < (digit+1) * 10^k"
    using Suc.prems(2)
    by (simp add: power_Suc div_less_iff_less_mult ac_simps)
  have nonempty: "0 < x div 10"
    by (rule less_le_trans[OF _ lo]) (use positive in simp)
  have large: "\<not> x < 10" using nonempty by simp
  let ?n = "decimal_digit_count (x div 10)"
  obtain e where power: "?n = Suc e"
    using decimal_digit_count_positive[of "x div 10"] by (cases ?n) auto
  have reversed: "decimal_reverse x =
      10 * (x mod 10 * 10^e) + decimal_reverse (x div 10)"
  proof -
    have count: "decimal_digit_count x = Suc ?n"
      using large by (simp add: decimal_digit_count.simps)
    show ?thesis
      by (subst decimal_reverse.simps)
        (simp add: large count power power_Suc ac_simps)
  qed
  show ?case
    using Suc.IH[OF lo hi] by (simp only: reversed mod_mult_self4)
qed

theorem five_trailing_five_two_step_port:
  assumes last: "x mod 10 = 5"
  shows "five_reverse_step (five_reverse_step x) mod 50 = 10"
proof (cases "x < 10")
  case True
  have "x = 5" using True last by simp
  then show ?thesis
    by (simp add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps)
next
  case False
  let ?k = "decimal_digit_count (x div 10)"
  let ?power = "(10::nat)^?k"
  have count: "decimal_digit_count x = Suc ?k"
    using False by (simp add: decimal_digit_count.simps)
  have step: "five_reverse_step x =
      25 * ?power + 5 * decimal_reverse (x div 10)"
    unfolding five_reverse_step_def
    by (subst decimal_reverse.simps) (simp add: False count last algebra_simps)
  have below: "decimal_reverse (x div 10) < ?power"
    by (rule decimal_reverse_below_digit_power)
  have lo: "2 * 10^(Suc ?k) \<le> five_reverse_step x"
    unfolding step power_Suc by linarith
  have hi: "five_reverse_step x < (2+1) * 10^(Suc ?k)"
    using below by (simp add: step power_Suc; linarith)
  have digit: "decimal_reverse (five_reverse_step x) mod 10 = 2"
    by (rule five_reverse_units_from_head[OF _ _ lo hi]) simp_all
  show ?thesis
    by (subst five_reverse_step_def)
      (use digit mod_mult_mult1[of 5 "decimal_reverse (five_reverse_step x)" 10] in simp)
qed

lemma five_digit_field_append_decimal_digit:
  fixes q d :: nat
  assumes "d < 10"
  shows "five_digit_field (10*q+d) =
    five_digit_field q * 10^(five_digit_block_width d) + 5*d"
proof (cases "q = 0")
  case True
  then show ?thesis using assms
    by (simp add: five_digit_field_equation)
next
  case False
  have large: "\<not> 10*q+d < 10" using False by arith
  have quotient: "(10*q+d) div 10 = q" using assms by simp
  have residue: "(10*q+d) mod 10 = d" using assms by simp
  show ?thesis
    by (subst five_digit_field_equation) (simp only: large if_False quotient residue)
qed

theorem five_trailing_five_field_mod125:
  assumes last: "x mod 10 = 5"
  shows "five_digit_field (five_reverse_step (five_reverse_step x)) mod 125 = 50"
proof -
  let ?y = "five_reverse_step (five_reverse_step x)"
  let ?q = "?y div 10"
  let ?d = "?q mod 10"
  have tail: "?y mod 50 = 10" by (rule five_trailing_five_two_step_port[OF last])
  have divides: "(10::nat) dvd 50" by simp
  have units: "?y mod 10 = 0"
    using arg_cong[where f="\<lambda>z. z mod 10", OF tail]
    by (simp add: mod_mod_cancel[OF divides])
  have tens_five: "?q mod 5 = 1"
    using mod_mult2_eq[of ?y 10 5] tail units by simp
  have five_ten: "(5::nat) dvd 10" by simp
  have d_five: "?d mod 5 = 1"
    by (simp only: mod_mod_cancel[OF five_ten] tens_five)
  have small_digit: "d = 1 \<or> d = 6"
    if "d < 10" "d mod 5 = 1" for d :: nat
  proof -
    have q: "d div 5 < 2" using that(1) by (simp add: div_less_iff_less_mult)
    have split: "5 * (d div 5) + 1 = d"
      using div_mult_mod_eq[of d 5] that(2) by (simp add: mult.commute)
    have "d div 5 = 0 \<or> d div 5 = 1" using q by arith
    then show ?thesis using split by auto
  qed
  have tens: "?d = 1 \<or> ?d = 6" by (rule small_digit[OF _ d_five]) simp
  have y: "?y = 10 * ?q + 0"
    using div_mult_mod_eq[of ?y 10] units by (simp add: mult.commute)
  have q: "?q = 10 * (?q div 10) + ?d"
    using div_mult_mod_eq[of ?q 10] by (simp add: mult.commute)
  have field_eq: "five_digit_field ?y = five_digit_field (10 * ?q + 0)"
    by (rule arg_cong[OF y])
  have append_zero: "five_digit_field (10 * ?q + 0) =
      five_digit_field ?q * 10^(five_digit_block_width 0) + 5*0"
    by (rule five_digit_field_append_decimal_digit) simp
  have field: "five_digit_field ?y = 10 * five_digit_field ?q"
    using trans[OF field_eq append_zero]
    by (simp add: five_digit_block_width_def mult.commute)
  have q_field: "five_digit_field ?q = five_digit_field (10 * (?q div 10) + ?d)"
    by (rule arg_cong[OF q])
  have append_tens: "five_digit_field (10 * (?q div 10) + ?d) =
    five_digit_field (?q div 10) * 10^(five_digit_block_width ?d) + 5*?d"
    by (rule five_digit_field_append_decimal_digit) simp
  have before: "five_digit_field ?q =
    five_digit_field (?q div 10) * 10^(five_digit_block_width ?d) + 5*?d"
    by (rule trans[OF q_field append_tens])
  let ?z = "five_digit_field (?q div 10)"
  have multiple: "?z mod 5 = 0" by (rule five_digit_field_mod_five)
  from tens show ?thesis
  proof
    assume "?d = 1"
    then have head: "five_digit_field ?y = 100 * ?z + 50"
      using field before by (simp add: five_digit_block_width_def algebra_simps)
    obtain w where z: "?z = 5 * w"
      using multiple by (metis mod_eq_0_iff_dvd dvd_def)
    have split: "five_digit_field ?y = 125 * (4*w) + 50"
      by (simp add: head z mult.assoc)
    show ?thesis by (simp only: split mod_mult_self4; simp)
  next
    assume "?d = 6"
    then have head: "five_digit_field ?y = 1000 * ?z + 300"
      using field before by (simp add: five_digit_block_width_def algebra_simps)
    have expanded: "125 * (8*?z+2) + 50 = 1000 * ?z + 300"
      by (simp add: distrib_left mult.assoc add.assoc)
    have split: "five_digit_field ?y = 125 * (8*?z+2) + 50"
      by (rule trans[OF head expanded[symmetric]])
    show ?thesis by (simp only: split mod_mult_self4; simp)
  qed
qed

text \<open>
An authenticated trailing five two physical steps earlier licenses this
lift. Adding three represents subtracting two modulo five without
truncation in natural arithmetic.
\<close>

theorem five_trailing_five_lift_mod1125:
  assumes last: "x mod 10 = 5"
    and parent: "p = five_digit_field (five_reverse_step (five_reverse_step x)) mod 225"
  shows "five_digit_field (five_reverse_step (five_reverse_step x)) mod 1125 =
    p + 225 * ((p div 25 + 3) mod 5)"
proof -
  let ?v = "five_digit_field (five_reverse_step (five_reverse_step x))"
  have v: "?v mod 125 = 50" by (rule five_trailing_five_field_mod125[OF last])
  have divides: "(25::nat) dvd 125" by simp
  have zero: "?v mod 25 = 0"
    using arg_cong[where f="\<lambda>z. z mod 25", OF v]
    by (simp add: mod_mod_cancel[OF divides])
  obtain u where scale: "?v = 25*u"
    using zero by (metis mod_eq_0_iff_dvd dvd_def)
  have scaled_v: "25 * (u mod 5) = 50"
    using v mod_mult_mult1[of 25 u 5] by (simp add: scale)
  have u5: "u mod 5 = 2" using scaled_v by linarith
  have p9: "p = 25 * (u mod 9)"
    using parent mod_mult_mult1[of 25 u 9] by (simp add: scale)
  have v45: "?v mod 1125 = 25 * (u mod 45)"
    using mod_mult_mult1[of 25 u 45] by (simp add: scale)
  let ?b = "u div 9 mod 5"
  have u45: "u mod 45 = 9 * ?b + u mod 9"
    using mod_mult2_eq[of u 9 5] by simp
  have five_45: "(5::nat) dvd 45" by simp
  have small: "(9*?b + u mod 9) mod 5 = 2"
    using arg_cong[where f="\<lambda>z. z mod 5", OF u45]
    by (simp add: u5 mod_mod_cancel[OF five_45])
  have quotient: "b = (a+3) mod 5"
    if "b < 5" "(9*b+a) mod 5 = 2" for a b :: nat
  proof -
    have equality: "(9*b+a+(b+3)) mod 5 = (2+(b+3)) mod 5"
      using mod_add_left_eq[of "9*b+a" 5 "b+3"] that(2) by simp
    have left: "9*b+a+(b+3) = 5*(2*b)+(a+3)"
      by (simp add: algebra_simps; linarith)
    have right: "2+(b+3) = 5+b" by arith
    have cancel_left: "(5*(2*b)+(a+3)) mod 5 = (a+3) mod 5"
      by (rule mod_mult_self4)
    have cancel_right: "(5+b) mod 5 = b" using that(1) by simp
    show ?thesis using equality left right cancel_left cancel_right by metis
  qed
  have b: "?b = (u mod 9 + 3) mod 5"
    by (rule quotient[OF _ small]) simp
  show ?thesis using v45 u45 p9 b by (simp add: algebra_simps)
qed

ML \<open>
  val checked = @{thms five_field_third_place_needs_source
    five_h_9967_cutoff_and_checked_work five_trailing_five_two_step_port
    five_trailing_five_field_mod125 five_trailing_five_lift_mod1125};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "moving cut uses an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "moving cut has skipped proofs" else ();
\<close>
end
