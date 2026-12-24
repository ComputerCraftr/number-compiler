theory Double_Reverse_Quadratic_Prefix
  imports Double_Reverse_Quadratic_Hull.Double_Reverse_Quadratic_Hull
begin

lemma source_digit_shift:
  "source_digit (10^n*x) k = source_digit x (n+k)"
  by (simp add: source_digit_def tail_frac_def power_add mult_ac)

lemma shifted_mask_field:
  "field_value (threshold5_digit \<circ> source_digit (10^n*(2^i*sqrt 2))) =
    field_value (\<lambda>k. height_bits i (n+k))"
  by (rule arg_cong[where f=field_value])
     (rule ext, simp add: height_bits_def source_digit_shift)

lemma coupled_prefix_real:
  fixes x C Y Q k m :: real and n :: nat
  assumes affine: "Y = 4*x-Q-198*C"
    and integer: "x = I + (k+frac (10^n*x))/10^n"
    and mask: "C = (m+field_value (threshold5_digit \<circ> source_digit (10^n*x))/10)/(10*10^n)"
  shows "4*I-Q+(20*k-99*m)/(5*10^n) \<le> Y"
    "Y \<le> 4*I-Q+(20*k-99*m+9)/(5*10^n)"
proof -
  let ?v = "field_value (threshold5_digit \<circ> source_digit (10^n*x))"
  note hull = coupled_fractional_hull[of "10^n*x"]
  have coupled: "0 \<le> 20*frac (10^n*x)-99*(?v/10)"
    "20*frac (10^n*x)-99*(?v/10) \<le> 9" using hull by linarith+
  show "4*I-Q+(20*k-99*m)/(5*10^n) \<le> Y"
    "Y \<le> 4*I-Q+(20*k-99*m+9)/(5*10^n)"
    by (rule coupled_prefix_splice[OF _ affine integer mask coupled]; simp)+
qed

lemma mask_prefix_remainder:
  "height_mask i = (real (height_prefix i n) +
    field_value (threshold5_digit \<circ> source_digit (10^n*(2^i*sqrt 2)))/10)/(10*10^n)"
  using height_mask_residual[where i=i and n=n]
  by (simp only: shifted_mask_field power_Suc; simp add: field_simps; linarith)

ML \<open>
  val checked = @{thms source_digit_shift shifted_mask_field coupled_prefix_real mask_prefix_remainder};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted prefix splice";
\<close>
end
