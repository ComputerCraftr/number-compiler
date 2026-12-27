theory XOR_Reverse_Octal_Enclosed_Source
  imports XOR_Reverse_Octal_Exact_Source_Sound.XOR_Reverse_Octal_Exact_Source_Sound
    Shared_Machin_Radix_Readout.Shared_Machin_Radix_Readout
begin

text \<open>The enclosure must come from an independently established source.
The common issuer core checks the finite shape, product, carry and band.
An independently established enclosure additionally binds its encoded word
to the intended real source. This is not a refinement of the Python checker.\<close>

lemma octal_enclosure_floor:
  fixes x lo hi :: real
  assumes lower: "lo \<le> x" and upper: "x < hi"
    and cell_lower: "real r \<le> (8::real)^k * lo"
    and cell_upper: "(8::real)^k * hi \<le> real (Suc r)"
  shows "floor ((8::real)^k * x) = int r"
  using radix_enclosure_floor[where radix=8 and x=x and lo=lo and hi=hi and r=r and k=k]
    lower upper cell_lower cell_upper by simp

lemma octal_pi_offset_enclosure_floor:
  fixes lo hi :: real
  assumes "lo \<le> pi" "pi < hi"
    "real r \<le> (8::real)^k * (real offset + lo)"
    "(8::real)^k * (real offset + hi) \<le> real (Suc r)"
  shows "floor ((8::real)^k * (real offset + pi)) = int r"
  by (rule octal_enclosure_floor[where lo="real offset + lo" and hi="real offset + hi"])
    (use assms in auto)

corollary octal_pi_offset_issuer_sound:
  fixes lo hi x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> real offset + pi"
    and lower: "lo \<le> pi" and upper: "pi < hi"
    and cell_lower: "real (octal_issuer_encoded w) \<le>
      (8::real)^(length (fraction_msd w)) * (real offset + lo)"
    and cell_upper: "(8::real)^(length (fraction_msd w)) * (real offset + hi) \<le>
      real (Suc (octal_issuer_encoded w))"
    and x_def: "x \<equiv> real offset + pi"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    and "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
proof -
  have nonneg_x: "0 \<le> x" using nonneg unfolding x_def .
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    using octal_pi_offset_enclosure_floor[OF lower upper cell_lower cell_upper]
    unfolding x_def .
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF accepted nonneg_x floor])
  show "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF accepted nonneg_x floor])
  show "length (returned_digits w) = count"
    by (rule octal_issuer_exact_source_sound(1)[OF accepted digits octal_integer_digit_bound])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    using octal_issuer_exact_source_sound(2)[OF accepted digits octal_integer_digit_bound]
    unfolding first_def reflected_def by simp
  fix n assume n: "n < count"
  show "returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
    using octal_issuer_exact_source_sound(3)[OF accepted digits octal_integer_digit_bound n]
    unfolding first_def reflected_def by simp
qed

lemma octal_enclosure_positive_control:
  "floor ((8::real)^0 * (3/2)) = (1::int)"
  using octal_enclosure_floor[where lo=1 and hi=2 and r=1 and x="3/2" and k=0] by simp

lemma octal_enclosure_crossing_negative:
  "(1::real) \<le> 5/2 \<and> (5/2::real) < 3 \<and> floor (5/2::real) \<noteq> (1::int)"
  by simp

lemma octal_pi_offset_positive_control:
  "floor ((8::real)^0 * (real (120::nat) + pi)) = (123::int)"
proof -
  have sine: "sin (pi/6) \<le> pi/6" by (rule sin_x_le_x) simp
  have lower: "3 \<le> pi" using sine unfolding sin_30 by linarith
  note result = octal_pi_offset_enclosure_floor[OF lower pi_less_4,
    where k=0 and r=123 and offset=120]
  show ?thesis using result by simp
qed

lemma octal_pi_offset_negative_control:
  "floor (real (120::nat) + pi) \<noteq> (122::int)"
  using octal_pi_offset_positive_control by simp

lemma octal_encode_horner:
  "octal_encode xs = horner_sum id (8::nat) (rev xs)"
  unfolding octal_encode_def by (rule radix_horner_foldl)

lemma octal_issuer_encoded_fraction_split:
  "octal_issuer_encoded w = octal_encode (rev (whole_lsd w)) * 8^(length (fraction_msd w)) +
    horner_sum id 8 (rev (fraction_msd w))"
  unfolding octal_issuer_encoded_def octal_encode_horner
  by (simp add: horner_sum_append algebra_simps)

corollary machin_octal_checked_source:
  fixes offset extra n5 n239 scale divisor :: nat and lower upper :: int
  assumes scale_eq: "scale = 8^(length (fraction_msd w)+extra)" and divisor_eq: "divisor = 8^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and core: "octal_issuer_core m start count w"
    and stop5: "scale < atan_divisor 5 n5" and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and encoded: "lower div int divisor = int (octal_issuer_encoded w)"
  shows "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
proof -
  have radix: "1 < (8::nat)" by simp
  have word_valid: "\<forall>d\<in>set (fraction_msd w). d < 8"
    using core by (auto simp: octal_issuer_core_def list_all_iff Let_def)
  have split: "lower div int divisor =
      int (octal_encode (rev (whole_lsd w))) * int (8^(length (fraction_msd w))) +
      int (horner_sum id 8 (rev (fraction_msd w)))"
    using encoded octal_issuer_encoded_fraction_split[of w] by simp
  have width: "length (fraction_msd w) = length (fraction_msd w)" by (rule refl)
  note source = machin_radix_checked_horner_readout[
    OF scale_eq divisor_eq lower_eq upper_eq radix stop5 stop239 equal width word_valid split]
  have floor: "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) =
      int (octal_issuer_encoded w)"
    using source(1) encoded by simp
  have nonneg: "0 \<le> real offset + pi" using pi_gt_zero by simp
  have digits: "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule octal_issuer_source_digits_from_floor[OF core nonneg floor])
  show "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule digits)
  show "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF core nonneg floor])
  show "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF core octal_issuer_checked_source_binding[OF core digits]])
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    using source(2) by simp
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
    using source(3) by simp
qed

ML \<open>
  val checked = @{thms octal_enclosure_floor octal_pi_offset_enclosure_floor
    octal_pi_offset_issuer_sound octal_enclosure_positive_control octal_enclosure_crossing_negative
    octal_pi_offset_positive_control octal_pi_offset_negative_control
    octal_encode_horner octal_issuer_encoded_fraction_split machin_octal_checked_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted enclosed-source issuer bridge";
\<close>

end
