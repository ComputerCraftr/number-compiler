theory Double_Reverse_Quadratic_Y123_Source
  imports Double_Reverse_Quadratic_Prefix.Double_Reverse_Quadratic_Prefix
begin

text \<open>Every output below is the actual right-then-left open-tail
readout applied to the padded integer digits and the exact fractional source.
The real-value identities carry the integer threshold digits explicitly.\<close>
definition quadratic_seed_output :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "quadratic_seed_output i tens units = 10 * field_value
    (tail_pass False (tail_pass True (quadratic_padded_source tens units
      (source_digit (2^i*sqrt 2)))))"

lemma quadratic_seed_output_affine:
  fixes i tens units :: nat
  assumes tens: "tens < 3" and units: "units < 10"
    and floor: "floor (2^i*sqrt 2) = int (10*tens+units)"
  shows "quadratic_seed_output i tens units =
    4*(2^i*sqrt 2)-(99/5)*real (10*threshold5_digit tens+threshold5_digit units)-198*height_mask i"
proof -
  let ?z = "(2::real)^i*sqrt 2"
  let ?x = "quadratic_padded_source tens units (source_digit ?z)"
  have d: "?x n < 10" for n by (rule quadratic_padded_decimal) (use tens units source_digit_bound in auto)
  have b: "?x 0 = 0" "?x 1 < 3" using tens by (simp_all add: quadratic_padded_source_def)
  have td: "tens < 10" using tens by arith
  have sd: "source_digit ?z n < 10" for n by (rule source_digit_bound)
  note vals = quadratic_padded_values[where tens=tens and units=units and fractional="source_digit ?z", OF td units sd]
  have source_value: "field_value (source_digit ?z) = 10*(?z-real (10*tens+units))"
    using fractional_field_value[of ?z] floor by (simp add: frac_def; linarith)
  have mask: "field_value (threshold5_digit \<circ> source_digit ?z) = 100*height_mask i"
    by (simp add: height_mask_def height_bits_def)
  have source: "field_value (?x \<circ> Suc) = ?z/10"
    by (simp only: vals(1) source_value of_nat_add of_nat_mult of_nat_numeral; simp add: field_simps)
  have threshold: "field_value (threshold5_digit \<circ> (?x \<circ> Suc)) =
      real (10*threshold5_digit tens+threshold5_digit units)/10+height_mask i"
    by (simp only: vals(2) mask of_nat_add of_nat_mult of_nat_numeral; simp add: field_simps)
  show ?thesis unfolding quadratic_seed_output_def
    by (rule oriented_output_from_source[where x="?x" and X="?z" and C="height_mask i"
      and I="real (10*threshold5_digit tens+threshold5_digit units)", OF d b source threshold])
qed

lemma sqrt8_scaled: "sqrt (8::real) = 2*sqrt 2"
  using real_sqrt_mult[of 4 2] by simp
lemma sqrt32_scaled: "sqrt (32::real) = 4*sqrt 2"
  using real_sqrt_mult[of 16 2] by simp
lemma sqrt128_scaled: "sqrt (128::real) = 8*sqrt 2"
  using real_sqrt_mult[of 64 2] by simp

lemma quadratic_Y1_affine:
  "quadratic_seed_output 1 0 2 = 4*(2*sqrt 2)-198*height_mask 1"
  using quadratic_seed_output_affine[where i=1 and tens=0 and units=2]
    sqrt8_integer_floor sqrt8_scaled by (simp add: threshold5_digit_def)

lemma quadratic_Y2_affine:
  "quadratic_seed_output 2 0 5 = 4*(4*sqrt 2)-99/5-198*height_mask 2"
  using quadratic_seed_output_affine[where i=2 and tens=0 and units=5]
    sqrt32_integer_floor sqrt32_scaled by (simp add: threshold5_digit_def)

lemma quadratic_Y3_affine:
  "quadratic_seed_output 3 1 1 = 4*(8*sqrt 2)-198*height_mask 3"
  using quadratic_seed_output_affine[where i=3 and tens=1 and units=1]
    sqrt128_integer_floor sqrt128_scaled by (simp add: threshold5_digit_def)

text \<open>In each case the supplied integer root bracket and the checked
999-bit threshold prefix directly yield the output enclosure.\<close>
lemma quadratic_seed_enclosure:
  fixes X Y Q S K :: real and i :: nat
  assumes affine: "Y = 4*X-Q-198*height_mask i"
    and root: "S \<le> 10^1000*X" "10^1000*X \<le> S+1"
    and prefix: "real (height_prefix i 999) = K"
  shows "4*S-10^1000*Q-198*K-22 \<le> 10^1000*Y"
    "10^1000*Y \<le> 4*(S+1)-10^1000*Q-198*K"
proof -
  have mask: "0 \<le> (10::real)^1000*height_mask i-K"
    "(10::real)^1000*height_mask i-K \<le> 1/9"
    using height_mask_999[of i] prefix by (simp_all only: prefix)
  have pos: "0 < (10::real)^1000" by (rule zero_less_power) simp
  show "4*S-10^1000*Q-198*K-22 \<le> 10^1000*Y"
    "10^1000*Y \<le> 4*(S+1)-10^1000*Q-198*K"
    by (rule oriented_output_enclosure[where F="(10::real)^1000" and X=X and Y=Y and Q=Q
      and C="height_mask i" and S=S and K=K, OF pos affine root mask])+
qed

ML \<open>
  val checked = @{thms quadratic_seed_output_affine quadratic_Y1_affine quadratic_Y2_affine
    quadratic_Y3_affine quadratic_seed_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic output identities";
\<close>
end
