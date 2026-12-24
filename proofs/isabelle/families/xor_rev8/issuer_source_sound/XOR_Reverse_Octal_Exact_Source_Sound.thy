theory XOR_Reverse_Octal_Exact_Source_Sound
  imports XOR_Reverse_Octal_Issuer_Check.XOR_Reverse_Octal_Issuer_Check
begin

text \<open>These corollaries combine the existing checked finite issuer, exact
source floor and canonical marker results. They do not establish an
implementation refinement or a pi enclosure.\<close>

corollary octal_issuer_rational_exact_sound:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Rational p q) m start count w"
    and nonneg: "0 \<le> x" and source: "x * real q = real p"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w)) first"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    and "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
proof -
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    by (rule octal_issuer_rational_floor[OF octal_issuer_check_components(1)[OF accepted] source])
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF accepted nonneg floor])
  have binding: "octal_issuer_source_binding w first reflected start"
    using octal_issuer_checked_source_binding[OF accepted digits]
    unfolding first_def reflected_def by simp
  have bound: "\<And>j. reflected j < 8"
    unfolding reflected_def first_def octal_fixed_reflect_def
    by (rule octal_first_xor_source_bound[OF octal_integer_digit_bound])
  have positive: "0 < m"
    using accepted unfolding octal_issuer_check_def Let_def by auto
  show "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    by (rule octal_issuer_rational_width[OF accepted nonneg source])
  show "length (returned_digits w) = count"
    by (rule octal_issuer_source_sound(1)[OF accepted binding bound positive])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    by (rule octal_issuer_source_sound(2)[OF accepted binding bound positive])
  fix n assume n: "n < count"
  show "returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
    by (rule octal_issuer_source_sound(3)[OF accepted binding bound positive n])
qed

corollary octal_issuer_root_exact_sound:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Root p q degree) m start count w"
    and nonneg: "0 \<le> x" and source: "x^degree * real q = real p"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w)) first"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    and "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
proof -
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    by (rule octal_issuer_root_floor[OF octal_issuer_check_components(1)[OF accepted] nonneg source])
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF accepted nonneg floor])
  have binding: "octal_issuer_source_binding w first reflected start"
    using octal_issuer_checked_source_binding[OF accepted digits]
    unfolding first_def reflected_def by simp
  have bound: "\<And>j. reflected j < 8"
    unfolding reflected_def first_def octal_fixed_reflect_def
    by (rule octal_first_xor_source_bound[OF octal_integer_digit_bound])
  have positive: "0 < m"
    using accepted unfolding octal_issuer_check_def Let_def by auto
  show "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    by (rule octal_issuer_root_width[OF accepted nonneg source])
  show "length (returned_digits w) = count"
    by (rule octal_issuer_source_sound(1)[OF accepted binding bound positive])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    by (rule octal_issuer_source_sound(2)[OF accepted binding bound positive])
  fix n assume n: "n < count"
  show "returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
    by (rule octal_issuer_source_sound(3)[OF accepted binding bound positive n])
qed

ML \<open>
  val checked = @{thms octal_issuer_rational_exact_sound octal_issuer_root_exact_sound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted exact-source soundness";
\<close>

end
