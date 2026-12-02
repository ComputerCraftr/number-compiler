theory Special_Factored_Quotient
  imports "HOL-Number_Theory.Number_Theory"
begin

text \<open>The source action finds a divisor in the candidate ring. These laws
are independent of whether a bounded source finds a proper divisor.\<close>

lemma signed_even_odd_norm:
  fixes e odd y :: int
  shows "(e+y*odd)*(e-y*odd) = e*e-(y*y)*odd*odd"
  by (simp add: algebra_simps)

lemma xor_middle_digit:
  fixes inlet receiving :: int
  assumes "inlet = 0 \<or> inlet = 1" "receiving = 0 \<or> receiving = 1"
  shows "(inlet + receiving) mod 2 - receiving = inlet * (1 - 2*receiving)"
  using assms by auto

lemma predecessor_common_denominator:
  "(1 - 2^21 :: int) = 16513 * (1 - 2^7)"
  by simp

lemma companion_cubic_identity:
  fixes a b c d y :: int
  shows "d^2 * (a+b*y+c*y^2+d*y^3) =
    a*d^2+b*d*(d*y)+c*(d*y)^2+(d*y)^3"
  by (simp add: algebra_simps power2_eq_square power3_eq_cube)

lemma companion_degree_five_identity:
  fixes a0 a1 a2 a3 a4 a5 y :: int
  shows "a5^4 * (a0+a1*y+a2*y^2+a3*y^3+a4*y^4+a5*y^5) =
    a0*a5^4+a1*a5^3*(a5*y)+a2*a5^2*(a5*y)^2+
      a3*a5*(a5*y)^3+a4*(a5*y)^4+(a5*y)^5"
  by (simp add: algebra_simps power_numeral_reduce)

lemma proper_factor_witness:
  fixes n factor cofactor :: nat
  assumes "n = factor*cofactor" "1 < factor" "1 < cofactor"
  shows "\<not> prime n"
proof -
  have factor_divides: "factor dvd n" using assms by auto
  have factor_pos: "0 < factor" using assms by simp
  have "factor * 1 < factor * cofactor"
    by (rule mult_strict_left_mono[OF assms(3) factor_pos])
  then have factor_less: "factor < n" using assms by simp
  show ?thesis
  proof
    assume "prime n"
    then have "factor = 1 \<or> factor = n"
      using factor_divides by (auto simp: prime_nat_iff)
    with assms factor_less show False by arith
  qed
qed

fun geometric :: "nat \<Rightarrow> int \<Rightarrow> int" where
  "geometric 0 y = 0"
| "geometric (Suc n) y = geometric n y + y^n"

lemma geometric_add:
  fixes y :: int
  shows "geometric (n+m) y = geometric n y + y^n * geometric m y"
  by (induction m) (simp_all add: power_add algebra_simps)

lemma geometric_double:
  fixes y :: int
  shows "geometric (2*n) y = geometric n y + y^n*geometric n y"
  by (metis geometric_add mult_2)

ML \<open>
  val checked = @{thms signed_even_odd_norm xor_middle_digit
    predecessor_common_denominator companion_cubic_identity companion_degree_five_identity
    proper_factor_witness geometric_double};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
