theory Double_Reverse_Quadratic_Y1_Minors
  imports Double_Reverse_Quadratic_Y1_Threshold.Double_Reverse_Quadratic_Y1_Threshold
begin

lemma y1_second_minor_limit: "y1_delta2 \<le> y1_minor_limit"
  by (simp only: y1_delta2_def y1_diag_product y1_cross_square y1_minor_limit_def; simp)
lemma y1_second_coordinate_floor: "86*y1_F \<le> \<bar>y1_K\<bar>"
  by (simp add: y1_F_def y1_K_literal)
lemma y1_third_budget: "6*10^664*y1_minor_limit \<le> 7397*(10::int)^1994"
proof -
  have exp: "(664::nat)+1333 = 1994+3" by simp
  have eqpow: "(10::int)^664*10^1333 = 10^1994*10^3"
    by (simp only: power_add[symmetric] exp)
  have small: "(6::int)*10^3 = 6000" by simp
  have eq: "(6::int)*10^664*10^1333 = 6000*10^1994"
    apply (subst mult.assoc)
    apply (subst eqpow)
    apply (subst mult.commute[of "(10::int)^1994"])
    by (simp only: mult.assoc[symmetric] small)
  have factor: "(6000::int) \<le> 7397" by simp
  have pow: "(0::int) \<le> 10^1994" by (rule zero_le_power) simp
  have bound: "(6000::int)*10^1994 \<le> 7397*10^1994"
    by (rule mult_right_mono[OF factor pow])
  show ?thesis unfolding y1_minor_limit_def using bound by (simp only: eq)
qed

ML \<open>
  val checked = @{thms y1_first_minor y1_second_minor y1_second_minor_limit
    y1_second_coordinate_floor y1_third_budget};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic minor bounds";
\<close>
end
