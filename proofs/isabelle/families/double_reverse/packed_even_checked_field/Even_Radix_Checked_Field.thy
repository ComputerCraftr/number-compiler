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

ML \<open>
  val checked = @{thms even_checked_right_raw_field
    even_checked_reduction_preserves_ratio even_checked_fractional_ratio
    even_checked_ratio_with_source_wrap
    even_checked_product_power_bound even_checked_sum_power_bound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted open-period checked field";
\<close>

end
