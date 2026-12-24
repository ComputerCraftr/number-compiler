theory Double_Reverse_Quadratic_Source
  imports Double_Reverse_Quadratic_Bridge.Double_Reverse_Quadratic_Bridge
begin

text \<open>The three value premises bind an exact source stream, its fractional
mask, and its integer digits. For sqrt 32 the integer mask is one, giving the
nonzero correction 99/5. Establishing those premises from source_digit is a
separate finite-prefix and infinite-tail obligation.\<close>
lemma oriented_output_from_source:
  fixes x :: digit_stream and X C I :: real
  assumes digits: "\<And>n. x n < 10"
    and boundary: "x 0 = 0" "x 1 < 3"
    and source: "field_value (x \<circ> Suc) = X/10"
    and mask: "field_value (threshold5_digit \<circ> (x \<circ> Suc)) = I/10+C"
  shows "10 * field_value (tail_pass False (tail_pass True x)) = 4*X-(99/5)*I-198*C"
proof -
  have zero: "threshold5_digit (x 0) = 0"
    using boundary by (simp add: threshold5_digit_def)
  have zero2:
    "threshold5_digit (tail_pass True x 0) = 0"
    using boundary by (simp_all add: threshold5_digit_def tail_pass_def double_reverse_first_pass_cell_def; arith)
  note equations = oriented_affine_field[where x=x, OF digits]
  show ?thesis by (simp only: equations source mask zero zero2; simp add: field_simps)
qed

corollary oriented_output_sqrt32:
  fixes x :: digit_stream and C :: real
  assumes digits: "\<And>n. x n < 10"
    and boundary: "x 0 = 0" "x 1 < 3"
    and source: "field_value (x \<circ> Suc) = sqrt 32/10"
    and mask: "field_value (threshold5_digit \<circ> (x \<circ> Suc)) = 1/10+C"
  shows "10 * field_value (tail_pass False (tail_pass True x)) = 4*sqrt 32-99/5-198*C"
  using oriented_output_from_source[where x=x, OF digits boundary source mask] by simp


lemma sqrt32_integer_floor: "floor (sqrt 32) = (5::int)"
proof -
  have lo: "(5::real) \<le> sqrt 32"
    using real_sqrt_le_mono[of "(5::real)^2" 32] by simp
  have hi: "sqrt (32::real) < 6"
    using real_sqrt_less_mono[of 32 "(6::real)^2"] by simp
  show ?thesis by (rule floor_unique[where z=5]) (use lo hi in simp_all)
qed

lemma sqrt32_integer_mask:
  "threshold5_digit (nat (floor (sqrt 32)) div 10) = 0 \<and>
   threshold5_digit (nat (floor (sqrt 32)) mod 10) = 1"
  by (simp add: sqrt32_integer_floor threshold5_digit_def)

definition quadratic_padded_source :: "nat \<Rightarrow> nat \<Rightarrow> digit_stream \<Rightarrow> digit_stream" where
  "quadratic_padded_source tens units fractional n =
    (if n=0 then 0 else if n=1 then tens else if n=2 then units else fractional (n-3))"

lemma quadratic_padded_decimal:
  assumes "tens < 10" "units < 10" "\<And>n. fractional n < 10"
  shows "quadratic_padded_source tens units fractional n < 10"
  using assms unfolding quadratic_padded_source_def by auto

lemma quadratic_padded_values:
  assumes digits: "tens < 10" "units < 10" "\<And>n. fractional n < 10"
  defines "x \<equiv> quadratic_padded_source tens units fractional"
  shows "field_value (x \<circ> Suc) = real tens + real units/10 + field_value fractional/100"
    and "field_value (threshold5_digit \<circ> (x \<circ> Suc)) =
      real (threshold5_digit tens) + real (threshold5_digit units)/10 +
        field_value (threshold5_digit \<circ> fractional)/100"
proof -
  have d: "x n < 10" for n unfolding x_def by (rule quadratic_padded_decimal[OF digits])
  have two: "field_value y = real (y 0) + real (y (Suc 0))/10 +
      field_value ((y \<circ> Suc) \<circ> Suc)/100" if valid: "\<And>i. y i < 10" for y
  proof -
    have shifted_bound: "(y \<circ> Suc) j < 10" for j by (simp add: valid)
    show ?thesis by (subst field_shift[where x="y \<circ> Suc", OF shifted_bound],
      subst field_shift[where x=y, OF valid]) (simp add: field_simps)
  qed
  have dd: "(x \<circ> Suc) i < 10" for i by (simp add: d)
  have md: "(threshold5_digit \<circ> (x \<circ> Suc)) i < 10" for i by (rule mask_decimal)
  have eq: "((x \<circ> Suc) \<circ> Suc) \<circ> Suc = fractional"
    unfolding x_def quadratic_padded_source_def by (rule ext) simp
  have eqm: "((threshold5_digit \<circ> (x \<circ> Suc)) \<circ> Suc) \<circ> Suc =
      threshold5_digit \<circ> fractional"
    unfolding x_def quadratic_padded_source_def by (rule ext) simp
  show "field_value (x \<circ> Suc) = real tens + real units/10 + field_value fractional/100"
    by (subst two[where y="x \<circ> Suc", OF dd], subst eq) (simp add: x_def quadratic_padded_source_def)
  show "field_value (threshold5_digit \<circ> (x \<circ> Suc)) =
      real (threshold5_digit tens) + real (threshold5_digit units)/10 +
        field_value (threshold5_digit \<circ> fractional)/100"
    by (subst two[where y="threshold5_digit \<circ> (x \<circ> Suc)", OF md], subst eqm)
       (simp add: x_def quadratic_padded_source_def)
qed

lemma sqrt2_integer_floor: "floor (sqrt 2) = (1::int)"
proof -
  have lo: "(1::real) \<le> sqrt 2" using real_sqrt_le_mono[of "(1::real)^2" 2] by simp
  have hi: "sqrt (2::real) < 2" using real_sqrt_less_mono[of 2 "(2::real)^2"] by simp
  show ?thesis by (rule floor_unique[where z=1]) (use lo hi in simp_all)
qed

lemma sqrt8_integer_floor: "floor (sqrt 8) = (2::int)"
proof -
  have lo: "(2::real) \<le> sqrt 8" using real_sqrt_le_mono[of "(2::real)^2" 8] by simp
  have hi: "sqrt (8::real) < 3" using real_sqrt_less_mono[of 8 "(3::real)^2"] by simp
  show ?thesis by (rule floor_unique[where z=2]) (use lo hi in simp_all)
qed

lemma sqrt128_integer_floor: "floor (sqrt 128) = (11::int)"
proof -
  have lo: "(11::real) \<le> sqrt 128" using real_sqrt_le_mono[of "(11::real)^2" 128] by simp
  have hi: "sqrt (128::real) < 12" using real_sqrt_less_mono[of 128 "(12::real)^2"] by simp
  show ?thesis by (rule floor_unique[where z=11]) (use lo hi in simp_all)
qed

lemma quadratic_integer_masks:
  "10*threshold5_digit (nat (floor (sqrt 2)) div 10) + threshold5_digit (nat (floor (sqrt 2)) mod 10) = 0"
  "10*threshold5_digit (nat (floor (sqrt 8)) div 10) + threshold5_digit (nat (floor (sqrt 8)) mod 10) = 0"
  "10*threshold5_digit (nat (floor (sqrt 32)) div 10) + threshold5_digit (nat (floor (sqrt 32)) mod 10) = 1"
  "10*threshold5_digit (nat (floor (sqrt 128)) div 10) + threshold5_digit (nat (floor (sqrt 128)) mod 10) = 0"
  by (simp_all add: sqrt2_integer_floor sqrt8_integer_floor sqrt32_integer_floor sqrt128_integer_floor threshold5_digit_def)


definition quadratic_Y0 :: real where
  "quadratic_Y0 = 10 * field_value (tail_pass False (tail_pass True
    (quadratic_padded_source 0 1 (source_digit (sqrt 2)))))"

lemma quadratic_Y0_affine:
  "quadratic_Y0 = 4*sqrt 2-198*height_mask 0"
proof -
  let ?x = "quadratic_padded_source 0 1 (source_digit (sqrt 2))"
  have digits: "?x n < 10" for n by (rule quadratic_padded_decimal) (simp_all add: source_digit_bound)
  have bound: "?x 0 = 0" "?x 1 < 3" by (simp_all add: quadratic_padded_source_def)
  have val: "field_value (source_digit (sqrt 2)) = 10*(sqrt 2-1)"
    using fractional_field_value[of "sqrt 2"] by (simp add: frac_def sqrt2_integer_floor; linarith)
  have mask: "field_value (threshold5_digit \<circ> source_digit (sqrt 2)) = 100*height_mask 0"
    by (simp add: height_mask_def height_bits_def)
  have dec: "(0::nat) < 10" "(1::nat) < 10" by simp_all
  have fr: "source_digit (sqrt 2) n < 10" for n by (rule source_digit_bound)
  note vals = quadratic_padded_values[where tens=0 and units=1 and fractional="source_digit (sqrt 2)", OF dec fr]
  have src: "field_value (?x \<circ> Suc) = sqrt 2 / 10"
    by (simp only: vals(1) val; simp add: field_simps)
  have msk: "field_value (threshold5_digit \<circ> (?x \<circ> Suc)) = 0/10+height_mask 0"
    by (simp only: vals(2) mask; simp add: threshold5_digit_def)
  show ?thesis unfolding quadratic_Y0_def
    using oriented_output_from_source[where x="?x" and X="sqrt 2" and C="height_mask 0" and I=0, OF digits bound src msk]
    by simp
qed

ML \<open>
  val checked = @{thms oriented_output_from_source oriented_output_sqrt32 sqrt32_integer_floor sqrt32_integer_mask quadratic_Y0_affine};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted oriented output link";
\<close>
end
