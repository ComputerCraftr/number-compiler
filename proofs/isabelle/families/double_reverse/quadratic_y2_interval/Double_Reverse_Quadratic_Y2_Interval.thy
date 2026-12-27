theory Double_Reverse_Quadratic_Y2_Interval
  imports Double_Reverse_Quadratic_Y2_Upper.Double_Reverse_Quadratic_Y2_Upper
    Double_Reverse_Quadratic_Interval_Adapter.Double_Reverse_Quadratic_Interval_Adapter
begin

lemma y2_conditional_interval_approximation:
  fixes s e :: real
  assumes cross: "(10::real)^1000*(s-e) \<le> of_int y2_lower"
    "of_int y2_upper \<le> (10::real)^1000*(s+e)"
  shows "\<bar>s-quadratic_seed_output 2 0 5\<bar> \<le> e"
proof -
  have positive: "0 < (10::real)^1000" by (rule zero_less_power) simp
  show ?thesis
    by (rule quadratic_scaled_interval_error[OF positive y2_output_enclosure cross])
qed

lemma y2_conditional_square_approximation:
  fixes s e :: real
  assumes cross: "((10::real)^1000)^2*(s-e) \<le> of_int (y2_lower*y2_lower)"
    "of_int (y2_upper*y2_upper) \<le> ((10::real)^1000)^2*(s+e)"
  shows "\<bar>s-(quadratic_seed_output 2 0 5)^2\<bar> \<le> e"
proof -
  have positive: "0 < (10::real)^1000" by (rule zero_less_power) simp
  have lower: "0 \<le> (of_int y2_lower :: real)" using y2_endpoint_order by simp
  have squared_cross:
    "((10::real)^1000)^2*(s-e) \<le> (of_int y2_lower :: real)^2"
    "(of_int y2_upper :: real)^2 \<le> ((10::real)^1000)^2*(s+e)"
    using cross by (simp_all only: of_int_mult power2_eq_square)
  show ?thesis
    by (rule quadratic_scaled_square_interval_error[OF positive lower y2_output_enclosure squared_cross])
qed

ML \<open>
  val checked = @{thms y2_conditional_interval_approximation y2_conditional_square_approximation y2_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic Y2 interval binding";
\<close>
end
