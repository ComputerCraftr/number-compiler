theory Double_Reverse_Quadratic_Y3_Interval
  imports Double_Reverse_Quadratic_Y3_Upper.Double_Reverse_Quadratic_Y3_Upper
    Double_Reverse_Quadratic_Interval_Adapter.Double_Reverse_Quadratic_Interval_Adapter
begin

lemma y3_conditional_interval_approximation:
  fixes s e :: real
  assumes cross: "(10::real)^1000*(s-e) \<le> of_int y3_lower"
    "of_int y3_upper \<le> (10::real)^1000*(s+e)"
  shows "\<bar>s-quadratic_seed_output 3 1 1\<bar> \<le> e"
proof -
  have positive: "0 < (10::real)^1000" by (rule zero_less_power) simp
  show ?thesis
    by (rule quadratic_scaled_interval_error[OF positive y3_output_enclosure cross])
qed

lemma y3_conditional_square_approximation:
  fixes s e :: real
  assumes cross: "((10::real)^1000)^2*(s-e) \<le> of_int (y3_lower*y3_lower)"
    "of_int (y3_upper*y3_upper) \<le> ((10::real)^1000)^2*(s+e)"
  shows "\<bar>s-(quadratic_seed_output 3 1 1)^2\<bar> \<le> e"
proof -
  let ?F = "(10::real)^1000"
  let ?Y = "quadratic_seed_output 3 1 1"
  have positive: "0 < ?F^2" by (intro zero_less_power) simp
  have lower_nonnegative: "0 \<le> (of_int y3_lower :: real)"
    using y3_endpoint_order by simp
  have value_nonnegative: "0 \<le> ?F*?Y"
    using y3_output_enclosure(1) lower_nonnegative by linarith
  have lower_cast: "(of_int (y3_lower*y3_lower) :: real) = (of_int y3_lower)^2"
    by (simp only: of_int_mult power2_eq_square)
  have upper_cast: "(of_int (y3_upper*y3_upper) :: real) = (of_int y3_upper)^2"
    by (simp only: of_int_mult power2_eq_square)
  have scale_square: "(?F*?Y)^2 = ?F^2*?Y^2" by (rule power_mult_distrib)
  have lower: "of_int (y3_lower*y3_lower) \<le> ?F^2*?Y^2"
    by (simp only: lower_cast scale_square[symmetric];
        rule power_mono[OF y3_output_enclosure(1) lower_nonnegative])
  have upper: "?F^2*?Y^2 \<le> of_int (y3_upper*y3_upper)"
    by (simp only: upper_cast scale_square[symmetric];
        rule power_mono[OF y3_output_enclosure(2) value_nonnegative])
  show ?thesis by (rule quadratic_scaled_interval_error[OF positive lower upper cross])
qed

ML \<open>
  val checked = @{thms y3_conditional_interval_approximation y3_conditional_square_approximation y3_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic Y3 interval binding";
\<close>
end
