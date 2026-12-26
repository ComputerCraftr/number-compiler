theory Double_Reverse_Quadratic_Y1_Approx
  imports Double_Reverse_Quadratic_Y1_Cross.Double_Reverse_Quadratic_Y1_Cross
begin

lemma y1_integer_scale: "1000*y1_F = witness0_F"
proof -
  have add: "(3::nat)+997=1000" by simp
  have small: "(10::int)^3=1000" by simp
  have power: "(10::int)^1000 = 1000*10^997"
    using power_add[where a="10::int" and m=3 and n=997] by (simp only: add small)
  show ?thesis using power by (simp only: y1_F_def witness0_F_def)
qed

lemma y1_scale_relation: "(of_int witness0_F :: real) = 1000 * of_int y1_F"
  using arg_cong[where f="of_int :: int \<Rightarrow> real", OF y1_integer_scale]
  by (simp only: of_int_mult of_int_numeral)

lemma y1_scaled_approximation:
  "\<bar>of_int y1_S-of_int y1_F*(quadratic_seed_output 1 0 2)\<bar> \<le> (1/1::real)"
  "\<bar>of_int y1_K-of_int y1_F*(quadratic_seed_output 1 0 2)^2\<bar> \<le> (11/20::real)"
proof -
  let ?F = "(of_int witness0_F :: real)"
  let ?P = "(of_int y1_F :: real)"
  let ?L = "(of_int y1_lower :: real)"
  let ?U = "(of_int y1_upper :: real)"
  let ?Y = "quadratic_seed_output 1 0 2"
  have fp: "0 < ?F" unfolding witness0_F_def of_int_power of_int_numeral by (rule zero_less_power) simp
  have lp: "0 \<le> ?L" using y1_endpoint_order by simp
  have bounds: "?L \<le> ?F*?Y" "?F*?Y \<le> ?U"
    using y1_output_enclosure by (simp_all only: witness0_F_def of_int_power of_int_numeral)
  have yp: "0 \<le> ?F*?Y" using lp bounds by linarith
  have sq: "?L^2 \<le> (?F*?Y)^2" "(?F*?Y)^2 \<le> ?U^2"
    by (rule power_mono[OF bounds(1) lp], rule power_mono[OF bounds(2) yp])
  have cast_a: "(of_int (1000*(1*y1_S-1)) :: real) \<le> of_int (1*y1_lower)"
    by (rule of_int_le_iff[THEN iffD2, OF y1_first_lower])
  have cast_b: "(of_int (1*y1_upper) :: real) \<le> of_int (1000*(1*y1_S+1))"
    by (rule of_int_le_iff[THEN iffD2, OF y1_first_upper])
  have cast_c: "(of_int (1000*witness0_F*(20*y1_K-11)) :: real) \<le> of_int (20*(y1_lower*y1_lower))"
    by (rule of_int_le_iff[THEN iffD2, OF y1_square_lower])
  have cast_d: "(of_int (20*(y1_upper*y1_upper)) :: real) \<le> of_int (1000*witness0_F*(20*y1_K+11))"
    by (rule of_int_le_iff[THEN iffD2, OF y1_square_upper])
  have a: "(1000::real)*(1*of_int y1_S-1) \<le> 1*?L"
    using cast_a by (simp only: of_int_mult of_int_diff of_int_numeral of_int_1)
  have b: "1*?U \<le> (1000::real)*(1*of_int y1_S+1)"
    using cast_b by (simp only: of_int_mult of_int_add of_int_numeral of_int_1)
  have c: "(1000::real)*?F*(20*of_int y1_K-11) \<le> 20*(?L*?L)"
    using cast_c by (simp only: of_int_mult of_int_diff of_int_numeral of_int_1)
  have d: "20*(?U*?U) \<le> (1000::real)*?F*(20*of_int y1_K+11)"
    using cast_d by (simp only: of_int_mult of_int_add of_int_numeral of_int_1)
  have scale_product: "?F*?Y = 1000*(?P*?Y)"
    by (simp only: y1_scale_relation mult.assoc)
  show "\<bar>of_int y1_S-?P*?Y\<bar> \<le> (1/1::real)"
    using a b bounds[unfolded scale_product] unfolding abs_le_iff by (intro conjI; simp only: algebra_simps; linarith)
  have product: "?F*(?P*?Y^2) = (?F*?Y)^2/1000"
    by (simp add: y1_scale_relation power2_eq_square algebra_simps)
  have lower: "?F*(of_int y1_K-11/20) \<le> ?F*(?P*?Y^2)"
    using c sq(1) product unfolding power2_eq_square by (simp only: algebra_simps; linarith)
  have upper: "?F*(?P*?Y^2) \<le> ?F*(of_int y1_K+11/20)"
    using d sq(2) product unfolding power2_eq_square by (simp only: algebra_simps; linarith)
  have "of_int y1_K-11/20 \<le> ?P*?Y^2" "?P*?Y^2 \<le> of_int y1_K+11/20"
    by (rule mult_left_le_imp_le[OF lower fp], rule mult_left_le_imp_le[OF upper fp])
  then show "\<bar>of_int y1_K-?P*?Y^2\<bar> \<le> (11/20::real)" unfolding abs_le_iff by (intro conjI; linarith)
qed

lemma y1_total_approximation:
  "\<bar>of_int y1_S-of_int y1_F*(quadratic_seed_output 1 0 2)\<bar>+
    \<bar>of_int y1_K-of_int y1_F*(quadratic_seed_output 1 0 2)^2\<bar> \<le> ((1/1)+(11/20)::real)"
  using y1_scaled_approximation by linarith

ML \<open>
  val checked = @{thms y1_scaled_approximation y1_total_approximation};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic real approximation";
\<close>
end
