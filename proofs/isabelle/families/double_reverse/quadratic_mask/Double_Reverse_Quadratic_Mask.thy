theory Double_Reverse_Quadratic_Mask
  imports Double_Reverse_Quadratic_Bridge.Double_Reverse_Quadratic_Bridge
begin

text \<open>The checked quotient and remainder supply the second coordinate
for a quadratic relation in a threshold-mask value. The bounds retain only
integer arithmetic and the existing infinite-tail mask estimate.\<close>
lemma mask_value_bounds:
  "0 \<le> height_mask i" "height_mask i \<le> 1"
proof -
  have lower: "0 \<le> field_value (height_bits i)" using remaining_field(1)[where i=i and n=0] by simp
  have upper: "field_value (height_bits i) \<le> 10/9" using remaining_field(2)[where i=i and n=0] by simp
  show "0 \<le> height_mask i" unfolding height_mask_def using lower by linarith
  show "height_mask i \<le> 1" unfolding height_mask_def using upper by linarith
qed

lemma quadratic_mask_approximation:
  fixes F C K W R :: real
  assumes positive: "0 < F"
    and source: "0 \<le> C" "C \<le> 1" "0 \<le> K"
    and prefix: "0 \<le> F*C-K" "F*C-K \<le> 1/9"
    and division: "K^2=F*W+R" "0 \<le> R" "R \<le> F"
  shows "\<bar>K-F*C\<bar>+\<bar>W-F*C^2\<bar> \<le> 7/5"
proof -
  have kp: "0 \<le> K/F" by (intro divide_nonneg_nonneg source positive[THEN less_imp_le])
  have kle: "K/F \<le> C"
    by (rule pos_divide_le_eq[OF positive, THEN iffD2]) (use prefix(1) in \<open>simp add: mult.commute\<close>)
  have both: "0 \<le> C+K/F" "C+K/F \<le> 2"
    using source kp kle by linarith+
  have rp: "0 \<le> R/F" and ru: "R/F \<le> 1"
    by (rule divide_nonneg_nonneg[OF division(2) less_imp_le[OF positive]], rule divide_le_eq_1_pos[OF positive, THEN iffD2, OF division(3)])
  have first: "0 \<le> (F*C-K)*(C+K/F)"
    by (intro mult_nonneg_nonneg prefix both)
  have second: "(F*C-K)*(C+K/F) \<le> (1/9)*2"
    by (rule mult_mono[OF prefix(2) both(2)]) (use both in simp_all)
  have identity: "F*C^2-W = (F*C-K)*(C+K/F)+R/F"
    using division(1) positive by (simp add: field_simps power2_eq_square; linarith)
  have first_error: "\<bar>K-F*C\<bar> \<le> 1/9" using prefix by (simp add: abs_le_iff; linarith)
  have second_error: "\<bar>W-F*C^2\<bar> \<le> 11/9"
    unfolding abs_le_iff using first second rp ru identity by linarith
  show ?thesis using first_error second_error by linarith
qed

ML \<open>
  val checked = @{thms mask_value_bounds quadratic_mask_approximation};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted mask quadratic approximation";
\<close>
end
