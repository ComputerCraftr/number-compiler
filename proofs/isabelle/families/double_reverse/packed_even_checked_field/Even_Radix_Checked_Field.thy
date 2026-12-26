theory Even_Radix_Checked_Field
  imports Complex_Main Even_Radix_Open_Period.Even_Radix_Open_Period
begin

text \<open>The field ratio is conditional on the checked source and seam. These
algebraic lemmas do not establish Python or native implementation refinement,
nor do they justify an unreserved allocation or a temporal power.\<close>

lemma even_checked_right_raw_field:
  fixes a d b k carry scale :: real
  assumes "d \<noteq> 0" "b \<noteq> 0" "scale \<noteq> 0"
  shows "(k*a*b*scale - (b*b-1)*carry*d) / (d*b*scale) =
    k*(a/d) - ((b*b-1)/b)*(carry/scale)"
  using assms by (simp add: field_simps algebra_simps)

lemma even_checked_reduction_preserves_ratio:
  fixes numerator denominator factor reduced_num reduced_den :: real
  assumes "factor \<noteq> 0" "denominator \<noteq> 0"
    "numerator = factor * reduced_num" "denominator = factor * reduced_den"
  shows "numerator / denominator = reduced_num / reduced_den"
  using assms by (simp add: field_simps)

lemma even_checked_fractional_ratio:
  fixes numerator denominator whole remainder digit_num digit_den :: real
  assumes "denominator \<noteq> 0" "digit_den \<noteq> 0"
    "numerator = whole * denominator + remainder"
    "digit_num * denominator = remainder * digit_den"
  shows "whole + digit_num / digit_den = numerator / denominator"
proof -
  have ratio: "digit_num / digit_den = remainder / denominator"
  proof (rule eq_divide_imp[OF assms(1)])
    show "digit_num / digit_den * denominator = remainder"
      unfolding times_divide_eq_left
      by (rule divide_eq_imp[OF assms(2) assms(4)])
  qed
  have split: "numerator / denominator = whole + remainder / denominator"
    using assms(1,3) by (simp add: add_divide_distrib)
  show ?thesis by (simp only: ratio split)
qed

theorem even_checked_ratio_with_source_wrap:
  fixes numerator denominator whole remainder digit_num digit_den :: real
  assumes "cycle \<noteq> []" "denominator \<noteq> 0" "digit_den \<noteq> 0"
    "numerator = whole * denominator + remainder"
    "digit_num * denominator = remainder * digit_den"
  shows "whole + digit_num / digit_den = numerator / denominator"
    and "even_period_output m d units prefix cycle (length prefix + length cycle) =
      even_open_triple m d (last cycle) (cycle ! 0) (cycle ! (1 mod length cycle))"
proof -
  show "whole + digit_num / digit_den = numerator / denominator"
    by (rule even_checked_fractional_ratio[OF assms(2-5)])
  show "even_period_output m d units prefix cycle (length prefix + length cycle) =
      even_open_triple m d (last cycle) (cycle ! 0) (cycle ! (1 mod length cycle))"
    by (rule even_period_wrap_seam[OF assms(1)])
qed

lemma even_checked_product_power_bound:
  fixes x y a b :: nat
  assumes "x < 2 ^ a" "y < 2 ^ b"
  shows "x * y < 2 ^ (a + b)"
proof -
  have "x * y < (2::nat) ^ a * 2 ^ b"
    using assms by (intro mult_strict_mono) simp_all
  then show ?thesis by (simp only: power_add)
qed

lemma even_checked_sum_power_bound:
  fixes x y a b :: nat
  assumes "x < 2 ^ a" "y < 2 ^ b"
  shows "x + y < 2 ^ (max a b + 1)"
proof -
  have left: "(2::nat) ^ a \<le> 2 ^ max a b"
    by (rule power_increasing) simp_all
  have right: "(2::nat) ^ b \<le> 2 ^ max a b"
    by (rule power_increasing) simp_all
  show ?thesis using assms left right
    by (simp add: power_Suc; linarith)
qed

text \<open>A finite source trace follows the actual quotient and remainder
checks, starting from the numerator of a proper fraction. The returned
remainder closes the source period; no shortest-period claim is needed.\<close>
lemma even_checked_trace_value:
  fixes b q :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes steps: "\<And>j. j < length digits \<Longrightarrow>
      digits ! j = (b * r j) div q \<and> r (Suc j) = (b * r j) mod q"
    and within: "k \<le> length digits"
  shows "q * even_owner_reverse_scan b 0 (take k digits) + r k = b^k * r 0"
  using within
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have below: "k < length digits" using Suc.prems by simp
  have prior: "k \<le> length digits" using below by simp
  have old: "q * even_owner_reverse_scan b 0 (take k digits) + r k = b^k * r 0"
    by (rule Suc.IH[OF prior])
  have step: "b * r k = q * (digits ! k) + r (Suc k)"
    using div_mult_mod_eq[of "b*r k" q] steps[OF below]
    by (simp add: mult.commute add.commute)
  have scan: "even_owner_reverse_scan b 0 (take (Suc k) digits) =
      even_owner_reverse_scan b 0 (take k digits) * b + digits ! k"
    by (simp add: take_Suc_conv_app_nth[OF below] even_owner_reverse_scan_value algebra_simps)
  have calculation:
      "q * (even_owner_reverse_scan b 0 (take k digits) * b + digits ! k) + r (Suc k) =
        b * (q * even_owner_reverse_scan b 0 (take k digits) + r k)"
  proof -
    let ?word = "even_owner_reverse_scan b 0 (take k digits)"
    have "q * (?word*b + digits ! k) + r (Suc k) = b*(q*?word) + (q*(digits ! k) + r (Suc k))"
      by (simp add: algebra_simps)
    also have "... = b*(q*?word) + b*r k" by (simp only: step[symmetric])
    also have "... = b*(q*?word + r k)" by (simp only: distrib_left)
    finally show ?thesis .
  qed
  show ?case by (simp only: scan calculation old power_Suc; simp add: algebra_simps)
qed

lemma even_checked_first_return_ratio:
  fixes b numerator q :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes base: "2 \<le> b" and proper: "0 < numerator" "numerator < q"
    and nonempty: "digits \<noteq> []"
    and start: "r 0 = numerator" and returned: "r (length digits) = numerator"
    and steps: "\<And>j. j < length digits \<Longrightarrow>
      digits ! j = (b * r j) div q \<and> r (Suc j) = (b * r j) mod q"
  shows "real (even_owner_reverse_scan b 0 digits) /
      real (b^(length digits)-1) = real numerator / real q"
    and "even_owner_reverse_scan b 0 digits < b^(length digits)-1"
proof -
  let ?word = "even_owner_reverse_scan b 0 digits"
  let ?scale = "b^(length digits)-1"
  have qpos: "0 < q" using proper by linarith
  have length: "0 < length digits" using nonempty by simp
  have pow: "1 < b^(length digits)" by (rule one_less_power) (use base length in auto)
  have scale: "0 < ?scale" using pow by simp
  have trace: "q * ?word + numerator = b^(length digits) * numerator"
    using even_checked_trace_value[OF steps, of "length digits"] start returned by simp
  have decomposition: "b^(length digits) = ?scale + 1" using pow by arith
  have expanded: "b^(length digits) * numerator = numerator * ?scale + numerator"
  proof -
    have "b^(length digits) * numerator = (?scale+1)*numerator"
      by (rule arg_cong[OF decomposition, where f="\<lambda>x. x*numerator"])
    also have "... = ?scale * numerator + 1 * numerator" by (rule distrib_right)
    also have "... = numerator * ?scale + numerator"
      by (simp only: mult_1_left mult.commute)
    finally show ?thesis .
  qed
  have identity: "q * ?word = numerator * ?scale"
    using trans[OF trace expanded] by simp
  have cast: "real ?word * real q = real numerator * real ?scale"
    using identity by (simp only: of_nat_mult[symmetric] mult.commute)
  have qreal: "(real q) \<noteq> 0" using qpos by simp
  have sreal: "(real ?scale) \<noteq> 0"
    by (rule gr_implies_not_zero, rule of_nat_0_less_iff[THEN iffD2, OF scale])
  have result: "0 + real ?word / real ?scale = real numerator / real q"
    by (rule even_checked_fractional_ratio[where whole=0 and remainder="real numerator", OF qreal sreal])
       (use cast in simp_all)
  show "real ?word / real ?scale = real numerator / real q" using result by simp
  have strict: "numerator * ?scale < q * ?scale"
    by (rule mult_strict_right_mono[OF proper(2) scale])
  have "?word * q < ?scale * q" using strict identity by (simp add: mult.commute)
  then show "?word < ?scale" by simp
qed

lemma even_checked_trace_digit_carry:
  fixes m d q b :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes m: "0 < m" and d: "0 < d" and base: "b = m*d" and q: "0 < q"
    and at: "j < length digits" and bound: "r j < q" and incoming: "incoming < m"
    and digit: "digits ! j = (b * r j) div q"
  shows "digits ! j < b" "digits ! j div d < m"
    "(m*(digits ! j)+incoming) div b = digits ! j div d"
    "(m*(digits ! j)+incoming) mod b = m*(digits ! j mod d)+incoming"
proof -
  have bpos: "0 < b" using m d base by simp
  have product: "b * r j < b * q" by (rule mult_strict_left_mono[OF bound bpos])
  have digit_bound: "digits ! j < b" using product q unfolding digit
    by (simp add: div_less_iff_less_mult mult.commute)
  show "digits ! j < b" by (rule digit_bound)
  have bound_md: "digits ! j < m*d" using digit_bound base by simp
  show "digits ! j div d < m" by (rule even_h_port_quotient_bound[OF d bound_md])
  show "(m*(digits ! j)+incoming) div b = digits ! j div d"
    "(m*(digits ! j)+incoming) mod b = m*(digits ! j mod d)+incoming"
    unfolding base by (rule generic_even_carry_quotient_and_digit[OF m d incoming])+
qed

lemma even_checked_first_return_wrap:
  assumes "digits \<noteq> []"
  shows "even_period_output m d units [] digits (length digits) =
    even_open_triple m d (last digits) (digits ! 0) (digits ! (1 mod length digits))"
  using even_period_wrap_seam[where prefix="[]" and m=m and d=d and units=units, OF assms] by simp

ML \<open>
  val checked = @{thms even_checked_right_raw_field
    even_checked_reduction_preserves_ratio even_checked_fractional_ratio
    even_checked_ratio_with_source_wrap even_checked_trace_value
    even_checked_first_return_ratio even_checked_trace_digit_carry even_checked_first_return_wrap
    even_checked_product_power_bound even_checked_sum_power_bound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted open-period checked field";
\<close>

end
