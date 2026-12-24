theory Double_Reverse_Quadratic_Hull
  imports Double_Reverse_Quadratic_Source.Double_Reverse_Quadratic_Source
begin

lemma coupled_digit_range:
  assumes "d < 10"
  shows "0 \<le> (20::int)*int d-99*int (threshold5_digit d)"
    and "(20::int)*int d-99*int (threshold5_digit d) \<le> 81"
  by (cases "5 \<le> d"; simp add: threshold5_digit_def; use assms in arith)+

definition coupled_field :: "digit_stream \<Rightarrow> real" where
  "coupled_field x = (20*field_value x-99*field_value (threshold5_digit \<circ> x))/50"

lemma coupled_field_bounds:
  assumes digits: "\<And>n. x n < 10"
  shows "0 \<le> coupled_field x" "coupled_field x \<le> 9/5"
proof -
  let ?a = "\<lambda>n. 20*place x n"
  let ?b = "\<lambda>n. 99*place (threshold5_digit \<circ> x) n"
  let ?v = "\<lambda>n. ?a n-?b n"
  let ?upper = "\<lambda>n. 81*(1/10::real)^n"
  have sa: "summable ?a" by (rule summable_mult, rule place_summable[OF digits])
  have sb: "summable ?b" by (rule summable_mult, rule place_summable) (simp add: threshold5_digit_def)
  have sv: "summable ?v" by (rule summable_diff[OF sa sb])
  have su: "summable ?upper" by (rule summable_mult) simp
  have range: "0 \<le> ?v n" "?v n \<le> ?upper n" for n
  proof -
    have raw: "0 \<le> 20*real (x n)-99*real (threshold5_digit (x n))"
      "20*real (x n)-99*real (threshold5_digit (x n)) \<le> 81"
      by (cases "5 \<le> x n"; simp add: threshold5_digit_def; use digits[of n] in linarith)+
    show "0 \<le> ?v n" using mult_right_mono[OF raw(1), of "(1/10::real)^n"]
      by (simp add: place_def algebra_simps)
    show "?v n \<le> ?upper n" using mult_right_mono[OF raw(2), of "(1/10::real)^n"]
      by (simp add: place_def algebra_simps)
  qed
  have eq: "coupled_field x = (\<Sum>n. ?v n)/50"
    unfolding coupled_field_def field_value_def
    using suminf_diff[OF sa sb] suminf_mult[OF place_summable[OF digits], of 20]
      suminf_mult[OF place_summable[where x="threshold5_digit \<circ> x", OF mask_decimal], of 99]
    by simp
  have low: "0 \<le> (\<Sum>n. ?v n)" by (rule suminf_nonneg[OF sv range(1)])
  have high: "(\<Sum>n. ?v n) \<le> (\<Sum>n. ?upper n)" by (rule suminf_le[OF range(2) sv su])
  have top: "(\<Sum>n. ?upper n) = 90" by (simp add: suminf_mult suminf_geometric)
  show "0 \<le> coupled_field x" "coupled_field x \<le> 9/5" using low high top unfolding eq by linarith+
qed

lemma coupled_fractional_hull:
  "0 \<le> 4*frac t-198*(field_value (threshold5_digit \<circ> source_digit t)/100)"
  "4*frac t-198*(field_value (threshold5_digit \<circ> source_digit t)/100) \<le> 9/5"
proof -
  have eq: "4*frac t-198*(field_value (threshold5_digit \<circ> source_digit t)/100) =
    coupled_field (source_digit t)"
    unfolding coupled_field_def by (subst fractional_field_value[symmetric]) (simp add: field_simps)
  show "0 \<le> 4*frac t-198*(field_value (threshold5_digit \<circ> source_digit t)/100)"
    by (subst eq, rule coupled_field_bounds(1), rule source_digit_bound)
  show "4*frac t-198*(field_value (threshold5_digit \<circ> source_digit t)/100) \<le> 9/5"
    by (subst eq, rule coupled_field_bounds(2), rule source_digit_bound)
qed

text \<open>The prefix splice is an exact algebraic interface. The two
remainder equations are discharged by source digit and mask prefix owners.\<close>
lemma coupled_prefix_splice:
  fixes F X C tail k m Q Y :: real
  assumes positive: "0 < F"
    and affine: "Y = 4*X-Q-198*C"
    and integer: "X = I + (k+tail)/F"
    and masks: "C = (m+u)/(10*F)"
    and coupled: "0 \<le> 20*tail-99*u" "20*tail-99*u \<le> 9"
  shows "4*I-Q+(20*k-99*m)/(5*F) \<le> Y"
    "Y \<le> 4*I-Q+(20*k-99*m+9)/(5*F)"
proof -
  have eq: "Y = 4*I-Q+(20*k-99*m+(20*tail-99*u))/(5*F)"
    unfolding affine integer masks using positive by (simp add: field_simps)
  have pos: "0 < 5*F" using positive by simp
  show "4*I-Q+(20*k-99*m)/(5*F) \<le> Y"
    by (subst eq, rule add_left_mono, rule divide_right_mono) (use coupled pos in linarith)+
  show "Y \<le> 4*I-Q+(20*k-99*m+9)/(5*F)"
    by (subst eq, rule add_left_mono, rule divide_right_mono) (use coupled pos in linarith)+
qed

ML \<open>
  val checked = @{thms coupled_digit_range coupled_field_bounds coupled_fractional_hull coupled_prefix_splice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted coupled hull";
\<close>
end
