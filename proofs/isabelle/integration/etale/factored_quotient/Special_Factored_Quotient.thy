theory Special_Factored_Quotient
  imports "HOL-Number_Theory.Number_Theory"
begin

text \<open>The source action finds a divisor in the candidate ring. These laws
are independent of whether a bounded source finds a proper divisor.\<close>

lemma signed_even_odd_norm:
  fixes e o y :: int
  shows "(e+y*o)*(e-y*o) = e*e-(y*y)*o*o"
  by (simp add: algebra_simps)

lemma companion_cubic_identity:
  fixes a b c d y :: int
  shows "d^2 * (a+b*y+c*y^2+d*y^3) =
    a*d^2+b*d*(d*y)+c*(d*y)^2+(d*y)^3"
  by (simp add: algebra_simps power2_eq_square power3_eq_cube)

lemma proper_factor_witness:
  fixes n factor cofactor :: nat
  assumes "n = factor*cofactor" "1 < factor" "1 < cofactor"
  shows "\<not> prime n"
  using assms by (metis prime_product_iff)

lemma geometric_double:
  fixes y :: int
  assumes "s = (\<Sum>i<n. y^i)"
  shows "(\<Sum>i<2*n. y^i) = s + y^n*s"
  using assms by (simp add: sum.lessThan_add power_add algebra_simps)

ML \<open>
  val checked = @{thms signed_even_odd_norm companion_cubic_identity
    proper_factor_witness geometric_double};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
