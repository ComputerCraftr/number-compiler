theory Double_Reverse_Height_Determinant
  imports Double_Reverse_Height_Bound
begin

text \<open>Factor the three-row Gram determinant before substituting any
large integers. The four source coordinates enter through a rank-one update
of the identity. Only two transformed rows are needed for the smaller minors.\<close>

definition det_three :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "det_three a b c d e f g h i = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)"

lemma determinant_three_product:
  fixes a b c d e f g h i j k l m n p q r s :: "'a::comm_ring_1"
  shows "det_three (a*j+b*m+c*q) (a*k+b*n+c*r) (a*l+b*p+c*s)
           (d*j+e*m+f*q) (d*k+e*n+f*r) (d*l+e*p+f*s)
           (g*j+h*m+i*q) (g*k+h*n+i*r) (g*l+h*p+i*s) =
         det_three a b c d e f g h i * det_three j k l m n p q r s"
  unfolding det_three_def by (simp add: algebra_simps)

lemma determinant_three_transpose:
  "det_three a d g b e h c f i = det_three a b c d e f g h i"
  unfolding det_three_def by (simp add: algebra_simps)

lemma determinant_three_rank_one:
  "det_three (1+F*F) (F*S) (F*K) (S*F) (1+S*S) (S*K) (K*F) (K*S) (1+K*K)
     = 1+F*F+S*S+K*K"
  unfolding det_three_def by (simp add: algebra_simps)

definition height_dot :: "'a::comm_ring_1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "height_dot F S K a b c d e f = a*d+b*e+c*f+(a*F+b*S+c*K)*(d*F+e*S+f*K)"

lemma height_dot_factor:
  "height_dot F S K a b c d e f =
    (a*(1+F*F)+b*(S*F)+c*(K*F))*d +
    (a*(F*S)+b*(1+S*S)+c*(K*S))*e +
    (a*(F*K)+b*(S*K)+c*(1+K*K))*f"
  unfolding height_dot_def by (simp add: algebra_simps)

lemma transformed_gram_determinant:
  "det_three (height_dot F S K a b c a b c) (height_dot F S K a b c d e f) (height_dot F S K a b c g h i)
     (height_dot F S K d e f a b c) (height_dot F S K d e f d e f) (height_dot F S K d e f g h i)
     (height_dot F S K g h i a b c) (height_dot F S K g h i d e f) (height_dot F S K g h i g h i)
   = (det_three a b c d e f g h i)^2 * (1+F*F+S*S+K*K)"
  unfolding height_dot_factor
  by (subst determinant_three_product, subst determinant_three_product,
      subst determinant_three_rank_one,
      subst determinant_three_transpose[where a=a and b=b and c=c and d=d and e=e and f=f and g=g and h=h and i=i],
      simp only: power2_eq_square mult_ac)


lemma determinant_unit_floor:
  fixes a b c d e f g h i F S K :: int
  assumes unit: "det_three a b c d e f g h i = 1 \<or> det_three a b c d e f g h i = -1"
  shows "F^2 \<le>
    det_three (height_dot F S K a b c a b c) (height_dot F S K a b c d e f) (height_dot F S K a b c g h i)
     (height_dot F S K d e f a b c) (height_dot F S K d e f d e f) (height_dot F S K d e f g h i)
     (height_dot F S K g h i a b c) (height_dot F S K g h i d e f) (height_dot F S K g h i g h i)"
proof -
  have sq: "det_three a b c d e f g h i ^ 2 = 1" using unit by auto
  show ?thesis unfolding transformed_gram_determinant sq
    using zero_le_power2[of S] zero_le_power2[of K]
    by (simp only: mult_1_left power2_eq_square; linarith)
qed

lemma determinant_threshold_general:
  fixes delta2 delta3 F :: int
  assumes delta3: "F^2 \<le> delta3" and delta2: "delta2 \<le> 10^q"
    and F: "10^n \<le> F" and exps: "Suc (p+q) = n*2"
  shows "7*10^p*delta2 \<le> delta3"
proof -
  have nonnegative: "0 \<le> (10::int)^j" for j by (rule zero_le_power) simp
  have low: "7*10^p*delta2 \<le> 7*10^p*10^q"
    by (rule mult_left_mono[OF delta2], rule mult_nonneg_nonneg[OF _ nonnegative]) simp
  have symbolic: "(7::int)*10^p*10^q \<le> (10^n)^2"
  proof -
    have t: "(7::int)*10^(p+q) \<le> 10*10^(p+q)"
      by (rule mult_right_mono[OF _ nonnegative]) simp
    show ?thesis using t
      by (simp only: mult.assoc power_add[symmetric] power_mult[symmetric]
          power_Suc[symmetric] exps)
  qed
  have sq: "(10^n)^2 \<le> F^2" by (rule power_mono[OF F nonnegative])
  show ?thesis by (rule order_trans[OF low order_trans[OF symbolic order_trans[OF sq delta3]]])
qed

lemma determinant_height_threshold:
  fixes delta2 delta3 F :: int
  assumes "F^2 \<le> delta3" "delta2 \<le> 10^1335" "10^1000 \<le> F"
  shows "7*10^664*delta2 \<le> delta3"
  by (rule determinant_threshold_general[OF assms]) simp
ML \<open>
  val checked = @{thms transformed_gram_determinant determinant_unit_floor determinant_height_threshold};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted determinant proof";
\<close>
end
