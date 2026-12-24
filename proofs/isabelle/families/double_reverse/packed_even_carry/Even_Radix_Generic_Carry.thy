theory Even_Radix_Generic_Carry
  imports Even_Radix_Packed_H_Local.Even_Radix_Packed_H_Local
begin

text \<open>Arithmetic of one source-supplied digit and carry. This does not
establish the finite-word reversal, zero-trim, or physical-width bridge.\<close>

lemma generic_even_carry_decomposition:
  fixes m d x c :: nat
  shows "m*x+c = (x div d)*(m*d) + (m*(x mod d)+c)"
proof -
  have split: "x = d * (x div d) + x mod d"
    using div_mult_mod_eq[of x d] by (simp add: mult.commute add.commute)
  have "m*x+c = m*(d*(x div d) + x mod d)+c"
      by (subst split[symmetric]) (rule refl)
  also have "... = (x div d)*(m*d) + (m*(x mod d)+c)"
      by (simp only: distrib_left add.assoc mult.assoc mult.left_commute mult.commute)
  finally show ?thesis .
qed

lemma generic_even_carry_remainder_bound:
  fixes m d x c :: nat
  assumes "0 < m" "0 < d" "c < m"
  shows "m*(x mod d)+c < m*d"
  by (rule even_h_mixed_digit_bound[OF assms])

lemma generic_even_carry_quotient_and_digit:
  fixes m d x c :: nat
  assumes m: "0 < m" and d: "0 < d" and c: "c < m"
  shows "(m*x+c) div (m*d) = x div d"
    "(m*x+c) mod (m*d) = m*(x mod d)+c"
proof -
  have bound: "m*(x mod d)+c < m*d"
    by (rule generic_even_carry_remainder_bound[OF m d c])
  have split: "m*x+c = (m*(x mod d)+c) + (m*d)*(x div d)"
    using generic_even_carry_decomposition[where m=m and d=d and x=x and c=c]
    by (simp add: algebra_simps)
  show "(m*x+c) div (m*d) = x div d"
    by (subst split) (simp add: bound m d div_less)
  show "(m*x+c) mod (m*d) = m*(x mod d)+c"
    by (subst split) (simp add: bound)
qed

lemma generic_even_packed_pair_local:
  fixes m d lp hp lo hi :: nat
  assumes m: "0 < m" and d: "0 < d"
      and digits: "lp < m*d" "hp < m*d" "lo < m*d" "hi < m*d"
  defines "a \<equiv> m*(hp mod d) + lp div d"
      and "f \<equiv> m*(lo mod d) + hp div d"
      and "s \<equiv> m*(hi mod d) + lo div d"
  shows "a < m*d"
    "f div d + m*(a mod d) = (m*a + f div d) mod (m*d)"
    "s div d + m*(f mod d) = (m*f + s div d) mod (m*d)"
proof -
  have lp: "lp div d < m" using even_h_port_quotient_bound[OF d digits(1)] .
  have hp: "hp div d < m" using even_h_port_quotient_bound[OF d digits(2)] .
  have lo: "lo div d < m" using even_h_port_quotient_bound[OF d digits(3)] .
  show "a < m*d"
    using generic_even_carry_remainder_bound[OF m d lp] unfolding a_def .
  have fb: "f < m*d"
    using generic_even_carry_remainder_bound[OF m d hp] unfolding f_def .
  have sb: "s < m*d"
    using generic_even_carry_remainder_bound[OF m d lo] unfolding s_def .
  have fc: "f div d < m" by (rule even_h_port_quotient_bound[OF d fb])
  have sc: "s div d < m" by (rule even_h_port_quotient_bound[OF d sb])
  show "f div d + m*(a mod d) = (m*a + f div d) mod (m*d)"
    using generic_even_carry_quotient_and_digit(2)[OF m d fc, of a] by (simp add: add.commute)
  show "s div d + m*(f mod d) = (m*f + s div d) mod (m*d)"
    using generic_even_carry_quotient_and_digit(2)[OF m d sc, of f] by (simp add: add.commute)
qed

lemma generic_even_product_width_envelope:
  fixes b m x n :: nat
  assumes "0 < b" "m \<le> b" "x < b^n"
  shows "m*x < b^(Suc n)"
proof -
  have low: "m*x \<le> b*x" using assms(2) by (rule mult_le_mono1)
  have high: "b*x < b * b^n" using assms(1,3) by simp
  show ?thesis using low high by (simp add: power_Suc mult.commute; linarith)
qed

lemma generic_even_digit_quotient_bound:
  fixes m d digit :: nat
  assumes "0 < d" "digit < m*d"
  shows "digit div d < m"
  by (rule even_h_port_quotient_bound[OF assms])

ML \<open>
 val checked = @{thms generic_even_carry_decomposition
   generic_even_carry_remainder_bound generic_even_carry_quotient_and_digit
   generic_even_packed_pair_local
   generic_even_product_width_envelope
   generic_even_digit_quotient_bound};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
