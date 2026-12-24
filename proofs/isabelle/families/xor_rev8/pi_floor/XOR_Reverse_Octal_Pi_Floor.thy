theory XOR_Reverse_Octal_Pi_Floor
  imports XOR_Reverse_Octal_Pi_Scaled.XOR_Reverse_Octal_Pi_Scaled
begin

text \<open>The mathematical equal-quotient check used by the radix source.
Its endpoints are signed integers, and the upper enclosure is inclusive.
This leaf does not claim that the Python loops, budgets or exceptions refine
these definitions.\<close>

definition machin_integer_lower :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "machin_integer_lower scale n5 n239 =
    16 * atan_integer_lower 5 scale n5 - 4 * atan_integer_upper 239 scale n239"

definition machin_integer_upper :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "machin_integer_upper scale n5 n239 =
    16 * atan_integer_upper 5 scale n5 - 4 * atan_integer_lower 239 scale n239"

lemma floor_equal_integer_endpoints:
  fixes x :: real and lower upper :: int and divisor :: nat
  assumes positive: "0 < divisor"
    and lower: "of_int lower \<le> x" and upper: "x \<le> of_int upper"
    and equal: "lower div int divisor = upper div int divisor"
  shows "floor (x / real divisor) = lower div int divisor"
proof -
  have dpos: "(0::real) < real divisor" using positive by simp
  have lo: "of_int lower / real divisor \<le> x / real divisor"
    by (rule divide_right_mono[OF lower]) (use dpos in simp)
  have hi: "x / real divisor \<le> of_int upper / real divisor"
    by (rule divide_right_mono[OF upper]) (use dpos in simp)
  have lo_floor: "floor (of_int lower / real divisor :: real) = lower div int divisor"
    using floor_divide_of_int_eq[of lower "int divisor"] by simp
  have hi_floor: "floor (of_int upper / real divisor :: real) = upper div int divisor"
    using floor_divide_of_int_eq[of upper "int divisor"] by simp
  have "lower div int divisor \<le> floor (x / real divisor)"
    using floor_mono[OF lo] lo_floor by simp
  moreover have "floor (x / real divisor) \<le> lower div int divisor"
    using floor_mono[OF hi] hi_floor equal by simp
  ultimately show ?thesis by simp
qed

theorem machin_radix_equal_quotient_floor:
  fixes radix digits extra offset n5 n239 scale divisor :: nat and lower upper :: int
  assumes scale_eq: "scale = radix^(digits+extra)" and divisor_eq: "divisor = radix^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and radix: "1 < radix"
    and stop5: "scale < atan_divisor 5 n5" and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
  shows "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
proof -
  have dpos: "0 < divisor" using radix unfolding divisor_eq by simp
  have lo: "of_int lower \<le> real scale * (real offset + pi)"
    using machin_scaled_enclosure(1)[OF stop5 stop239]
    unfolding lower_eq machin_integer_lower_def by (simp add: algebra_simps)
  have hi: "real scale * (real offset + pi) \<le> of_int upper"
    using machin_scaled_enclosure(2)[OF stop5 stop239]
    unfolding upper_eq machin_integer_upper_def by (simp add: algebra_simps)
  have floor: "floor ((real scale * (real offset + pi)) / real divisor) = lower div int divisor"
    by (rule floor_equal_integer_endpoints[OF dpos lo hi equal])
  have ratio: "real scale / real divisor = (real radix)^digits"
    using radix unfolding scale_eq divisor_eq by (simp add: of_nat_power power_add)
  have identity: "(real scale * (real offset + pi)) / real divisor =
      (real radix)^digits * (real offset + pi)"
    using ratio by (simp add: divide_inverse algebra_simps)
  show ?thesis using floor by (simp only: identity)
qed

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
proof -
  have floor: "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) =
      int (octal_issuer_encoded w)"
  proof -
    have exact: "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) =
        lower div int divisor"
      by (rule machin_radix_equal_quotient_floor[where radix=8 and digits="length (fraction_msd w)"
          and extra=extra and offset=offset and n5=n5 and n239=n239 and scale=scale
          and divisor=divisor and lower=lower and upper=upper])
        (use scale_eq divisor_eq lower_eq upper_eq stop5 stop239 equal in simp_all)
    show ?thesis using exact encoded by simp
  qed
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
qed

lemma machin_quotient_crossing_control:
  "(5::int) div 3 \<noteq> 6 div 3"
  by simp

lemma machin_quotient_same_cell_control:
  "floor ((7::real) / 3) = (2::int)"
  using floor_equal_integer_endpoints[where lower=7 and upper=8 and divisor=3 and x=7] by simp

ML \<open>
 val checked = @{thms floor_equal_integer_endpoints machin_radix_equal_quotient_floor
   machin_octal_checked_source machin_quotient_crossing_control machin_quotient_same_cell_control};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted scaled pi floor bridge";
\<close>

end
