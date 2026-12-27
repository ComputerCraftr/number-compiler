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
  have positive: "0 < (10::real)^1000" by (rule zero_less_power) simp
  have lower: "0 \<le> (of_int y3_lower :: real)" using y3_endpoint_order by simp
  have squared_cross:
    "((10::real)^1000)^2*(s-e) \<le> (of_int y3_lower :: real)^2"
    "(of_int y3_upper :: real)^2 \<le> ((10::real)^1000)^2*(s+e)"
    using cross by (simp_all only: of_int_mult power2_eq_square)
  show ?thesis
    by (rule quadratic_scaled_square_interval_error[OF positive lower y3_output_enclosure squared_cross])
qed

ML \<open>
  val checked = @{thms y3_conditional_interval_approximation y3_conditional_square_approximation y3_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic Y3 interval binding";
\<close>
end
