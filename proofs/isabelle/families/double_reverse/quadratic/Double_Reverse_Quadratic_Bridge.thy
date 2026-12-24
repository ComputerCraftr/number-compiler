theory Double_Reverse_Quadratic_Bridge
  imports Double_Reverse_Height_Split_Check.Double_Reverse_Height_Determinant
begin

text \<open>The output enclosure uses the oriented affine identity as an
explicit premise. A later source theorem must supply that identity and the
literal integer shift for each seed.\<close>
lemma oriented_output_enclosure:
  fixes F X Y Q C S K :: real
  assumes positive: "0 < F"
    and affine: "Y = 4*X-Q-198*C"
    and root: "S \<le> F*X" "F*X \<le> S+1"
    and mask: "0 \<le> F*C-K" "F*C-K \<le> 1/9"
  shows "4*S-F*Q-198*K-22 \<le> F*Y"
    and "F*Y \<le> 4*(S+1)-F*Q-198*K"
proof -
  have e: "F*Y = 4*(F*X)-F*Q-198*(F*C)" unfolding affine by (simp only: algebra_simps)
  show "4*S-F*Q-198*K-22 \<le> F*Y" using e root mask by linarith
  have up: "4*(F*X) \<le> 4*(S+1)" by (rule mult_left_mono[OF root(2)]) simp
  have lo: "198*K \<le> 198*(F*C)" by (rule mult_left_mono) (use mask(1) in linarith, simp)
  show "F*Y \<le> 4*(S+1)-F*Q-198*K" unfolding e by (intro diff_mono up lo order_refl)
qed

text \<open>A quadratic relation gives a short lattice vector whenever both
scaled approximations have bounded errors. The constant is deliberately
parameterized for the four individual certificates.\<close>
lemma quadratic_relation_error:
  fixes F Y v1 v2 H e :: real and A B D :: int
  assumes positive: "0 < H" "0 \<le> e"
    and bounds: "\<bar>of_int B\<bar> \<le> H" "\<bar>of_int D\<bar> \<le> H"
    and approx: "\<bar>v1-F*Y\<bar> + \<bar>v2-F*Y^2\<bar> \<le> e"
    and relation: "of_int A + of_int B*Y + of_int D*Y^2 = 0"
  shows "\<bar>of_int A*F+of_int B*v1+of_int D*v2\<bar> \<le> e*H"
proof -
  have e1: "\<bar>v1-F*Y\<bar> \<ge> 0" and e2: "\<bar>v2-F*Y^2\<bar> \<ge> 0" by simp_all
  have p: "\<bar>of_int B*(v1-F*Y)\<bar> \<le> H*\<bar>v1-F*Y\<bar>"
    using mult_right_mono[OF bounds(1) e1] by (simp only: abs_mult)
  have q: "\<bar>of_int D*(v2-F*Y^2)\<bar> \<le> H*\<bar>v2-F*Y^2\<bar>"
    using mult_right_mono[OF bounds(2) e2] by (simp only: abs_mult)
  have id: "of_int A*F+of_int B*v1+of_int D*v2 =
    of_int B*(v1-F*Y)+of_int D*(v2-F*Y^2)"
    using arg_cong[where f="\<lambda>x. x*F", OF relation] by (simp add: algebra_simps; linarith)
  have "\<bar>of_int A*F+of_int B*v1+of_int D*v2\<bar> \<le>
    \<bar>of_int B*(v1-F*Y)\<bar>+\<bar>of_int D*(v2-F*Y^2)\<bar>"
    unfolding id by (rule abs_triangle_ineq)
  moreover have "H*(\<bar>v1-F*Y\<bar>+\<bar>v2-F*Y^2\<bar>) \<le> H*e"
    by (rule mult_left_mono[OF approx]) (use positive in simp)
  ultimately show ?thesis using p q by (simp add: algebra_simps; linarith)
qed

lemma quadratic_vector_norm:
  fixes H e c a b d w :: real
  assumes pos: "0 < H" "0 \<le> e" "3+e^2 < c"
    and bounds: "\<bar>a\<bar> \<le> H" "\<bar>b\<bar> \<le> H" "\<bar>d\<bar> \<le> H" "\<bar>w\<bar> \<le> e*H"
  shows "a^2+b^2+d^2+w^2 < c*H^2"
proof -
  have square: "x^2 \<le> y^2" if "\<bar>x\<bar> \<le> y" "0 \<le> y" for x y :: real
    using power_mono[OF that(1), of 2] that by simp
  have aa: "a^2 \<le> H^2" "b^2 \<le> H^2" "d^2 \<le> H^2"
    using bounds pos by (auto intro: square)
  have ww: "w^2 \<le> (e*H)^2" by (rule square[OF bounds(4)]) (use pos in auto)
  have hp: "0 < H^2" using pos by simp
  have "(3+e^2)*H^2 < c*H^2" by (rule mult_strict_right_mono[OF pos(3) hp])
  then show ?thesis using aa ww by (simp add: power_mult_distrib algebra_simps; linarith)
qed

lemma quadratic_third_minor_floor:
  fixes a b c d e f g h i F V W B :: int
  assumes unit: "det_three a b c d e f g h i = 1 \<or> det_three a b c d e f g h i = -1"
    and lower: "0 \<le> B" "B*F \<le> \<bar>W\<bar>" "0 \<le> F"
  shows "(1+B^2)*F^2 \<le>
    det_three (height_dot F V W a b c a b c) (height_dot F V W a b c d e f) (height_dot F V W a b c g h i)
      (height_dot F V W d e f a b c) (height_dot F V W d e f d e f) (height_dot F V W d e f g h i)
      (height_dot F V W g h i a b c) (height_dot F V W g h i d e f) (height_dot F V W g h i g h i)"
proof -
  have sq: "det_three a b c d e f g h i ^ 2 = 1" using unit by auto
  have prod: "0 \<le> B*F" using lower by (simp add: mult_nonneg_nonneg)
  have power: "(B*F)^2 \<le> W^2" using power_mono[OF lower(2) prod, of 2] by simp
  have expand: "(1+B^2)*F^2 = F^2 + (B*F)^2"
    by (simp add: power_mult_distrib algebra_simps)
  have bound: "F^2 + (B*F)^2 \<le> 1+F^2+V^2+W^2"
    using power zero_le_power2[of V] by linarith
  show ?thesis unfolding transformed_gram_determinant sq
    using bound expand by (simp only: mult_1_left power2_eq_square)
qed

ML \<open>
  val checked = @{thms oriented_output_enclosure quadratic_relation_error quadratic_vector_norm quadratic_third_minor_floor};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic bridge";
\<close>
end
