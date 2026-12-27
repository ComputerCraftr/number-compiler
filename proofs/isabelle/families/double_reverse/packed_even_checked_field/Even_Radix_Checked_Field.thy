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

text \<open>A predecessor supplied by a reduced periodic source must be
checked against its forward remainder. The emitted backward digit is that
same forward quotient; these facts do not assert that an arbitrary source has
a predecessor or that an inverse implementation is correct.\<close>

lemma even_checked_backward_digit:
  fixes b q s r :: nat
  assumes q: "0 < q" and remainder: "r = (b*s) mod q"
  shows "b*s = q*((b*s-r) div q)+r"
    "(b*s-r) div q = (b*s) div q"
proof -
  have split: "b*s = q*((b*s) div q)+r"
    using div_mult_mod_eq[of "b*s" q] remainder by (simp add: mult.commute add.commute)
  have difference: "b*s-r = q*((b*s) div q)"
    using arg_cong[where f="\<lambda>x. x-r", OF split] by simp
  have digit: "(b*s-r) div q = (b*s) div q"
    using q by (simp only: difference; simp)
  show "b*s = q*((b*s-r) div q)+r" using split by (simp only: digit)
  show "(b*s-r) div q = (b*s) div q" by (rule digit)
qed

lemma even_checked_backward_trace_value:
  fixes b q :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes q: "0 < q"
    and backward: "\<And>j. j < length digits \<Longrightarrow>
      r (Suc j) = (b*r j) mod q \<and> digits!j = (b*r j-r (Suc j)) div q"
    and within: "k \<le> length digits"
  shows "q * even_owner_reverse_scan b 0 (take k digits) + r k = b^k * r 0"
proof (rule even_checked_trace_value[where b=b and q=q and r=r, OF _ within])
  fix j assume below: "j < length digits"
  have step: "r (Suc j) = (b*r j) mod q" by (rule backward[OF below, THEN conjunct1])
  have digit: "digits!j = (b*r j-r (Suc j)) div q" by (rule backward[OF below, THEN conjunct2])
  show "digits!j = (b*r j) div q \<and> r (Suc j) = (b*r j) mod q"
    using digit step even_checked_backward_digit(2)[OF q step] by simp
qed

lemma even_checked_backward_period_identity:
  fixes b q :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes q: "0 < q"
    and backward: "\<And>j. j < length digits \<Longrightarrow>
      r (Suc j) = (b*r j) mod q \<and> digits!j = (b*r j-r (Suc j)) div q"
    and closed: "r (length digits) = r 0"
  shows "q * even_owner_reverse_scan b 0 digits + r 0 = b^(length digits) * r 0"
  using even_checked_backward_trace_value[OF q backward, of "length digits"] closed by simp

lemma even_checked_neutral_addition_carry:
  fixes b c :: nat
  assumes base: "1 < b" and carry: "c \<le> 1"
  shows "(b-1+c) div b = c" "(b-1+c) mod b = (if c=0 then b-1 else 0)"
proof -
  have cases: "c=0 \<or> c=1" using carry by arith
  have small: "b-1 < b" using base by simp
  have full: "b-1+1=b" using base by simp
  show "(b-1+c) div b = c" using cases small full base by auto
  show "(b-1+c) mod b = (if c=0 then b-1 else 0)"
    using cases small full base by auto
qed

lemma even_checked_neutral_addition_run:
  fixes b c :: nat
  assumes base: "1 < b" and carry: "c \<le> 1" and neutral: "\<forall>d\<in>set digits. d=b-1"
  shows "fold (\<lambda>d incoming. (d+incoming) div b) digits c = c"
  using neutral carry
proof (induction digits arbitrary: c)
  case Nil then show ?case by simp
next
  case (Cons d digits)
  have d: "d=b-1" and tail: "\<forall>x\<in>set digits. x=b-1" using Cons.prems by auto
  have step: "(d+c) div b=c" using even_checked_neutral_addition_carry(1)[OF base Cons.prems(2)] d by simp
  show ?case using Cons.IH[OF tail Cons.prems(2)] by (simp only: fold_Cons comp_apply step)
qed

lemma even_checked_positive_cast:
  fixes k :: nat
  assumes "0 < k"
  shows "real k \<noteq> 0"
  using assms by simp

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
  note qreal = even_checked_positive_cast[OF qpos]
  note sreal = even_checked_positive_cast[OF scale]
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

lemma even_checked_returned_source_step:
  fixes b q numerator :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes nonempty: "digits \<noteq> []" and start: "r 0 = numerator"
    and returned: "r (length digits) = numerator"
    and steps: "\<And>j. j < length digits \<Longrightarrow>
      digits ! j = (b * r j) div q \<and> r (Suc j) = (b * r j) mod q"
  shows "even_period_source [] digits j = (b * r (j mod length digits)) div q"
    and "r (Suc j mod length digits) = (b * r (j mod length digits)) mod q"
proof -
  let ?p = "length digits"
  have positive: "0 < ?p" using nonempty by simp
  have index: "j mod ?p < ?p" using positive by simp
  have digit: "digits ! (j mod ?p) = (b * r (j mod ?p)) div q"
    using steps[OF index] by simp
  show "even_period_source [] digits j = (b * r (j mod length digits)) div q"
    using digit by (simp add: even_period_source_def)
  have step: "r (Suc (j mod ?p)) = (b * r (j mod ?p)) mod q"
    using steps[OF index] by simp
  have next_remainder: "r (Suc j mod ?p) = r (Suc (j mod ?p))"
  proof (cases "Suc (j mod ?p) = ?p")
    case True
    then show ?thesis using start returned by (simp add: mod_Suc)
  next
    case False
    then show ?thesis by (simp only: mod_Suc if_False)
  qed
  show "r (Suc j mod length digits) = (b * r (j mod length digits)) mod q"
    using next_remainder step by simp
qed

text \<open>The checked source cycle also determines its periodic carry field.
This is the infinite open-tail value, with no claim about execution of the
Python producer or the native pair implementation.\<close>
definition even_checked_periodic_carry_term :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> real" where
  "even_checked_periodic_carry_term b d digits j =
    real (even_period_source [] digits j div d) * (1 / real b)^(Suc j)"

lemma even_checked_weighted_word:
  fixes b :: nat and digits :: "nat list"
  assumes base: "0 < b" and within: "k \<le> length digits"
  shows "real (even_owner_reverse_scan b 0 (take k digits)) / (real b)^k =
    (\<Sum>j<k. real (digits ! j) / (real b)^(Suc j))"
  using within
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have below: "k < length digits" using Suc.prems by simp
  have old: "real (even_owner_reverse_scan b 0 (take k digits)) / (real b)^k =
      (\<Sum>j<k. real (digits ! j) / (real b)^(Suc j))"
    by (rule Suc.IH) (use below in simp)
  have scan: "even_owner_reverse_scan b 0 (take (Suc k) digits) =
      even_owner_reverse_scan b 0 (take k digits) * b + digits ! k"
    by (simp add: take_Suc_conv_app_nth[OF below] even_owner_reverse_scan_value algebra_simps)
  have nz: "(real b) \<noteq> 0" using base by simp
  show ?case unfolding scan sum.lessThan_Suc
    using old nz by (simp add: power_Suc of_nat_add of_nat_mult field_simps algebra_simps)
qed

lemma even_checked_periodic_carry_sum:
  fixes m d q b :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes m: "0 < m" and d: "0 < d" and base: "b = m*d" "2 \<le> b"
    and q: "0 < q" and nonempty: "digits \<noteq> []"
    and bound: "\<And>j. j < length digits \<Longrightarrow> r j < q"
    and steps: "\<And>j. j < length digits \<Longrightarrow>
      digits ! j = (b * r j) div q \<and> r (Suc j) = (b * r j) mod q"
  shows "(\<Sum>j. even_checked_periodic_carry_term b d digits j) =
    real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits)) /
      real (b^(length digits)-1)"
proof -
  let ?p = "length digits"
  let ?rho = "1 / real b"
  let ?f = "even_checked_periodic_carry_term b d digits"
  let ?word = "map (\<lambda>digit. digit div d) digits"
  have p: "0 < ?p" using nonempty by simp
  have bpos: "0 < b" using base(2) by simp
  have b_real: "(0::real) < real b" using bpos by simp
  have b_gt_one: "(1::real) < real b" using base(2) by simp
  have rho: "0 < ?rho" "?rho < 1"
    using b_real b_gt_one by (simp_all add: divide_less_eq)
  have carry_bound: "even_period_source [] digits j div d < m" for j
  proof -
    let ?i = "j mod ?p"
    have idx: "?i < ?p" using p by simp
    have digit: "digits ! ?i = (b * r ?i) div q" using steps[OF idx] by simp
    have incoming: "0 < m" by (rule m)
    have carry: "digits ! ?i div d < m"
      by (rule even_checked_trace_digit_carry(2)[where m=m and d=d and q=q and b=b
        and digits=digits and r=r and j="?i" and incoming=0,
        OF m d base(1) q idx bound[OF idx] incoming digit])
    show ?thesis using carry by (simp add: even_period_source_def)
  qed
  have majorant: "summable (\<lambda>j. real m * (?rho * ?rho^j))"
    by (intro summable_mult) (rule summable_geometric; use rho in simp)
  have summed: "summable ?f"
  proof (rule summable_comparison_test'[OF majorant, where N=0])
    fix j :: nat assume "0 \<le> j"
    have c: "real (even_period_source [] digits j div d) \<le> real m"
      using carry_bound[of j] by simp
    have nonnegative: "0 \<le> ?rho^(Suc j)" using rho by simp
    have compare: "real (even_period_source [] digits j div d) * ?rho^(Suc j) \<le>
        real m * ?rho^(Suc j)" by (rule mult_right_mono[OF c nonnegative])
    show "norm (?f j) \<le> real m * (?rho * ?rho^j)"
      using compare rho by (simp add: even_checked_periodic_carry_term_def power_Suc norm_mult algebra_simps)
  qed
  have shifted: "?f (j+?p) = ?rho^?p * ?f j" for j
    using even_period_source_shift[where prefix="[]" and n=j and cycle=digits]
    by (simp add: even_checked_periodic_carry_term_def power_add algebra_simps)
  have summed_shift: "(\<Sum>j. ?f (j+?p)) = ?rho^?p * (\<Sum>j. ?f j)"
    by (simp only: shifted suminf_mult[OF summed])
  have split: "(\<Sum>j. ?f j) = (\<Sum>j. ?f (j+?p)) + (\<Sum>j<?p. ?f j)"
    by (rule suminf_split_initial_segment[OF summed])
  have prefix: "(\<Sum>j<?p. ?f j) =
      real (even_owner_reverse_scan b 0 ?word) / (real b)^?p"
  proof -
    have summand: "?f j = real (?word ! j) / (real b)^(Suc j)" if "j < ?p" for j
      using that b_real by (simp add: even_checked_periodic_carry_term_def
        even_period_source_def power_divide)
    have word: "real (even_owner_reverse_scan b 0 ?word) / (real b)^?p =
        (\<Sum>j<?p. real (?word ! j) / (real b)^(Suc j))"
      using even_checked_weighted_word[where b=b and digits="?word" and k="?p", OF bpos]
      by simp
    have sums: "(\<Sum>j<?p. ?f j) = (\<Sum>j<?p. real (?word ! j) / (real b)^(Suc j))"
      by (rule sum.cong) (use summand in auto)
    show ?thesis using word sums by simp
  qed
  have pow: "1 < b^?p" by (rule one_less_power) (use base(2) p in auto)
  have pow_le: "1 \<le> b^?p" using pow by simp
  have nat_scale: "real (b^?p-1) = (real b)^?p - 1"
    using of_nat_diff[OF pow_le] by simp
  have scale_pos: "0 < b^?p - 1" using pow by simp
  let ?S = "(\<Sum>j. ?f j)"
  let ?W = "real (even_owner_reverse_scan b 0 ?word)"
  let ?B = "(real b)^?p"
  have nz: "?B \<noteq> 0" using b_real by simp
  have fixed: "?S = (?S + ?W) / ?B"
  proof -
    have "?S = ?rho^?p * ?S + ?W / ?B"
      by (rule trans[OF split], simp only: summed_shift prefix)
    also have "... = (?S + ?W) / ?B"
      by (simp add: power_divide add_divide_distrib)
    finally show ?thesis .
  qed
  have product: "?S * ?B = ?S + ?W" by (rule iffD1[OF nonzero_eq_divide_eq[OF nz] fixed])
  show ?thesis
  proof (rule eq_divide_imp[OF even_checked_positive_cast[OF scale_pos]])
    show "?S * real (b^?p-1) = ?W"
      by (simp only: nat_scale right_diff_distrib product mult_1_right add_diff_cancel_left)
  qed
qed

theorem even_checked_proper_source_carry_field:
  fixes m d q b numerator :: nat and digits :: "nat list" and r :: "nat \<Rightarrow> nat"
  assumes m: "0 < m" and d: "0 < d" and base: "b = m*d" "2 \<le> b"
    and proper: "0 < numerator" "numerator < q" and nonempty: "digits \<noteq> []"
    and start: "r 0 = numerator" and returned: "r (length digits) = numerator"
    and bound: "\<And>j. j < length digits \<Longrightarrow> r j < q"
    and steps: "\<And>j. j < length digits \<Longrightarrow>
      digits ! j = (b * r j) div q \<and> r (Suc j) = (b * r j) mod q"
  shows "real (even_owner_reverse_scan b 0 digits) / real (b^(length digits)-1) =
      real numerator / real q"
    and "(real m * (real m*real numerator*real b*real (b^(length digits)-1) -
      ((real b)^2-1)*real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits))*real q)) /
      (real q*real b*real (b^(length digits)-1)) =
      real m * (real m*(real numerator/real q) - (((real b)^2-1)/real b) *
        (\<Sum>j. even_checked_periodic_carry_term b d digits j))"
proof -
  have q: "0 < q" using proper by linarith
  have bpos: "0 < b" using base(2) by simp
  have len: "0 < length digits" using nonempty by simp
  have pow: "1 < b^(length digits)" by (rule one_less_power) (use base(2) len in auto)
  have scale: "0 < b^(length digits)-1" using pow by simp
  have ratio: "real (even_owner_reverse_scan b 0 digits) / real (b^(length digits)-1) =
      real numerator / real q"
    by (rule even_checked_first_return_ratio(1)[OF base(2) proper nonempty start returned steps])
  have carry: "(\<Sum>j. even_checked_periodic_carry_term b d digits j) =
      real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits)) /
        real (b^(length digits)-1)"
    by (rule even_checked_periodic_carry_sum[where m=m and d=d and q=q and b=b
      and digits=digits and r=r, OF m d base q nonempty bound steps])
  note qreal = even_checked_positive_cast[OF q]
  note breal = even_checked_positive_cast[OF bpos]
  note sreal = even_checked_positive_cast[OF scale]
  have field: "(real m*real numerator*real b*real (b^(length digits)-1) -
      ((real b)^2-1)*real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits))*real q) /
      (real q*real b*real (b^(length digits)-1)) =
      real m*(real numerator/real q) - (((real b)^2-1)/real b) *
        (real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits)) /
          real (b^(length digits)-1))"
    apply (simp only: power2_eq_square)
    apply (rule even_checked_right_raw_field[OF qreal breal sreal])
    done
  show "real (even_owner_reverse_scan b 0 digits) / real (b^(length digits)-1) =
      real numerator / real q" by (rule ratio)
  show "(real m * (real m*real numerator*real b*real (b^(length digits)-1) -
      ((real b)^2-1)*real (even_owner_reverse_scan b 0 (map (\<lambda>digit. digit div d) digits))*real q)) /
      (real q*real b*real (b^(length digits)-1)) =
      real m * (real m*(real numerator/real q) - (((real b)^2-1)/real b) *
        (\<Sum>j. even_checked_periodic_carry_term b d digits j))"
    using arg_cong[OF field, where f="\<lambda>x. real m*x"] carry
    by (simp only: divide_inverse mult.assoc)
qed

ML \<open>
  val checked = @{thms even_checked_right_raw_field
    even_checked_reduction_preserves_ratio even_checked_fractional_ratio
    even_checked_ratio_with_source_wrap even_checked_trace_value
    even_checked_first_return_ratio even_checked_trace_digit_carry even_checked_first_return_wrap
    even_checked_backward_digit even_checked_backward_trace_value even_checked_backward_period_identity
    even_checked_neutral_addition_carry even_checked_neutral_addition_run
    even_checked_returned_source_step even_checked_weighted_word even_checked_periodic_carry_sum
    even_checked_proper_source_carry_field
    even_checked_product_power_bound even_checked_sum_power_bound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted open-period checked field";
\<close>

end
