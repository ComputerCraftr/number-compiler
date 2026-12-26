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

ML \<open>
  val checked = @{thms octal_enclosure_floor octal_pi_offset_enclosure_floor
    octal_pi_offset_issuer_sound octal_enclosure_positive_control octal_enclosure_crossing_negative
    octal_pi_offset_positive_control octal_pi_offset_negative_control
    octal_encode_horner octal_issuer_encoded_fraction_split};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted enclosed-source issuer bridge";
\<close>

end
