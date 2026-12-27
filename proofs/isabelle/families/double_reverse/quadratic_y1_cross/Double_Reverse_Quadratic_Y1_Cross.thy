theory Double_Reverse_Quadratic_Y1_Cross
  imports Double_Reverse_Quadratic_Y1_Source_Product.Double_Reverse_Quadratic_Y1_Source_Product
begin

text \<open>Check the endpoint decomposition by multiplying the certified
quotient back. Both bounds use this identity without a second division.\<close>
lemma y1_first_bounds:
  "1000*(1*y1_S-1) \<le> 1*y1_lower"
  "1*y1_upper \<le> 1000*(1*y1_S+1)"
proof -
  have split: "y1_lower = 1000*y1_S + 980"
    by (simp only: y1_lower_literal y1_S_literal; simp)
  show "1000*(1*y1_S-1) \<le> 1*y1_lower"
    by (simp add: split algebra_simps)
  show "1*y1_upper \<le> 1000*(1*y1_S+1)"
    by (simp add: y1_upper_def split algebra_simps)
qed
lemmas y1_first_lower = y1_first_bounds(1)
lemmas y1_first_upper = y1_first_bounds(2)
lemma y1_common_product:
  "1000*witness0_F*(20*y1_K-11) = 1000*(20*(10^1000*y1_K)-11*10^1000)"
  "1000*witness0_F*(20*y1_K+11) = 1000*(20*(10^1000*y1_K)+11*10^1000)"
  unfolding witness0_F_def by (simp_all only: algebra_simps)

lemma y1_square_lower: "1000*witness0_F*(20*y1_K-11) \<le> 20*(y1_lower*y1_lower)"
  by (simp only: y1_lower_square y1_common_product(1) y1_scaled_square_literal; simp only: height_int_pow1000; simp)
lemma y1_square_upper: "20*(y1_upper*y1_upper) \<le> 1000*witness0_F*(20*y1_K+11)"
  by (simp only: y1_upper_square y1_common_product(2) y1_scaled_square_literal; simp only: height_int_pow1000; simp)

ML \<open>
  val checked = @{thms y1_first_bounds y1_first_lower y1_first_upper y1_square_lower y1_square_upper};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic approximation cross products";
\<close>
end
