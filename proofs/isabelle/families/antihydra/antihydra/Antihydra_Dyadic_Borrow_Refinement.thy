theory Antihydra_Dyadic_Borrow_Refinement
  imports Antihydra_Diagonal_Carry_Refinement Antihydra_Physical_Summary
begin

lemma antihydra_x15_three_bit_carry_stable:
  fixes digit carry :: nat
  assumes "1 \<le> digit" "digit \<le> 6" "carry < 15"
  shows "(15 * digit + (15 * digit + carry) div 8) div 8 =
    (15 * digit) div 7"
proof -
  have digit_cases: "digit = 1 \<or> digit = 2 \<or> digit = 3 \<or>
      digit = 4 \<or> digit = 5 \<or> digit = 6"
    using assms by arith
  have carry_cases: "carry = 0 \<or> carry = 1 \<or> carry = 2 \<or>
      carry = 3 \<or> carry = 4 \<or> carry = 5 \<or> carry = 6 \<or>
      carry = 7 \<or> carry = 8 \<or> carry = 9 \<or> carry = 10 \<or>
      carry = 11 \<or> carry = 12 \<or> carry = 13 \<or> carry = 14"
    using assms by arith
  show ?thesis using digit_cases carry_cases by auto
qed

lemma antihydra_x15_three_bit_carry_fixed:
  fixes digit :: nat
  assumes "1 \<le> digit" "digit \<le> 6"
  shows "(15 * digit + (15 * digit) div 7) div 8 = (15 * digit) div 7"
proof -
  have "digit = 1 \<or> digit = 2 \<or> digit = 3 \<or>
      digit = 4 \<or> digit = 5 \<or> digit = 6"
    using assms by arith
  then show ?thesis by auto
qed

lemma antihydra_signed_prefix_borrow:
  fixes raw correction modulus :: int
  assumes positive: "0 < modulus"
  shows "(raw - correction) div modulus =
    raw div modulus - correction div modulus -
      (if raw mod modulus < correction mod modulus then 1 else 0)"
proof -
  let ?b = "if raw mod modulus < correction mod modulus then 1 else 0"
  let ?r = "raw mod modulus - correction mod modulus + ?b * modulus"
  have raw_split: "raw = modulus * (raw div modulus) + raw mod modulus"
    using div_mult_mod_eq[of raw modulus] by (simp add: mult.commute)
  have correction_split:
    "correction = modulus * (correction div modulus) + correction mod modulus"
    using div_mult_mod_eq[of correction modulus] by (simp add: mult.commute)
  have lower: "0 \<le> ?r"
    using positive pos_mod_sign[of modulus raw] pos_mod_sign[of modulus correction]
      pos_mod_bound[of modulus raw] pos_mod_bound[of modulus correction]
    by (auto split: if_splits; linarith)
  have upper: "?r < modulus"
    using positive pos_mod_sign[of modulus raw] pos_mod_sign[of modulus correction]
      pos_mod_bound[of modulus raw] pos_mod_bound[of modulus correction]
    by (auto split: if_splits; linarith)
  have decomposition:
    "raw - correction = modulus * (raw div modulus - correction div modulus - ?b) + ?r"
    using raw_split correction_split by (simp add: algebra_simps)
  show ?thesis
    by (rule int_div_pos_eq[OF decomposition lower upper])
qed

theorem antihydra_x15_dyadic_boundary_borrow:
  "((10::int)^n * int (antihydra_family_orbit h n)) div 2^cut =
    ((15::int)^n * int h) div 2^cut -
    ((5::int)^n * antihydra_physical_floor_correction h n) div 2^cut -
    (if ((15::int)^n * int h) mod 2^cut <
      ((5::int)^n * antihydra_physical_floor_correction h n) mod 2^cut
      then 1 else 0)"
  using antihydra_signed_prefix_borrow[where modulus="2^cut"
      and raw="(15::int)^n * int h"
      and correction="(5::int)^n * antihydra_physical_floor_correction h n"]
    antihydra_physical_decimal_x15_identity[of n h]
  by simp

theorem antihydra_x15_dyadic_zero_prefix:
  assumes "cut \<le> n"
  shows "((15::int)^n * int h) mod 2^cut =
    ((5::int)^n * antihydra_physical_floor_correction h n) mod 2^cut"
proof -
  have divides_power: "(2::int)^cut dvd (10::int)^n"
    by (rule dvd_power_le) (use assms in simp_all)
  have divides_difference:
    "(2::int)^cut dvd ((15::int)^n * int h -
      (5::int)^n * antihydra_physical_floor_correction h n)"
  proof -
    have "(2::int)^cut dvd (10::int)^n * int (antihydra_family_orbit h n)"
      using divides_power by simp
    then show ?thesis
      by (simp only: antihydra_physical_decimal_x15_identity)
  qed
  show ?thesis using divides_difference by (simp add: mod_eq_dvd_iff)
qed

text \<open>A span has two ordered receiving boundaries.  Each subtraction
borrow is determined by the two lower remainders at that boundary.  The
ledger condition is a separate premise supplied by the physical source;
neither a carry nor equality of the cut digits proves it.\<close>

lemma antihydra_x15_product_boundary_ports:
  fixes h n cut :: nat
  defines "raw \<equiv> (15::int)^n * int h"
    and "correction \<equiv> (5::int)^n * antihydra_physical_floor_correction h n"
  shows "raw = 2^cut * (raw div 2^cut) + raw mod 2^cut \<and>
    correction = 2^cut * (correction div 2^cut) + correction mod 2^cut"
  using div_mult_mod_eq[of raw "(2::int)^cut"]
    div_mult_mod_eq[of correction "(2::int)^cut"]
  by (simp add: mult.commute)

lemma antihydra_product_carry_from_low_source:
  fixes factor source modulus :: int
  assumes "0 < modulus"
  shows "(factor * source) div modulus = factor * (source div modulus) +
    (factor * (source mod modulus)) div modulus"
proof -
  have split: "source = modulus * (source div modulus) + source mod modulus"
    using div_mult_mod_eq[of source modulus] by (simp add: mult.commute)
  have product_split:
    "factor * source = modulus * (factor * (source div modulus)) +
      factor * (source mod modulus)"
  proof -
    have "factor * source = factor * (modulus * (source div modulus) + source mod modulus)"
      by (rule arg_cong[OF split])
    also have "... = modulus * (factor * (source div modulus)) +
      factor * (source mod modulus)"
      by (simp only: distrib_left mult.assoc mult.commute mult.left_commute)
    finally show ?thesis .
  qed
  show ?thesis
    using assms by (simp only: product_split; simp add: add.commute)
qed

lemma antihydra_product_low_source_residue:
  fixes factor source :: int and width :: nat
  shows "(factor * source) mod 2^width =
    (factor * (source mod 2^width)) mod 2^width"
  by (simp add: mod_mult_right_eq)

theorem antihydra_x15_ordered_borrow_ports:
  fixes h n lo hi :: nat and balance minimum :: int
  assumes "lo \<le> hi" and safe: "0 \<le> balance + minimum"
  defines "raw \<equiv> (15::int)^n * int h"
    and "correction \<equiv> (5::int)^n * antihydra_physical_floor_correction h n"
  shows "0 \<le> balance + minimum \<and>
    ((10::int)^n * int (antihydra_family_orbit h n)) div 2^lo =
      raw div 2^lo - correction div 2^lo -
        (if raw mod 2^lo < correction mod 2^lo then 1 else 0) \<and>
    ((10::int)^n * int (antihydra_family_orbit h n)) div 2^hi =
      raw div 2^hi - correction div 2^hi -
        (if raw mod 2^hi < correction mod 2^hi then 1 else 0)"
  using safe antihydra_x15_dyadic_boundary_borrow[of n h lo]
    antihydra_x15_dyadic_boundary_borrow[of n h hi]
  by (simp add: raw_def correction_def)

theorem antihydra_blank_three_dyadic_borrow:
  "antihydra_block_safe 8 0 3 \<and>
    \<not> ah_halted ((ah_step ^^ 419) ah_blank) \<and>
    ((10::int)^3 * int (antihydra_family_orbit 8 3)) div 2^cut =
    ((15::int)^3 * 8) div 2^cut -
    ((5::int)^3 * antihydra_physical_floor_correction 8 3) div 2^cut -
    (if ((15::int)^3 * 8) mod 2^cut <
      ((5::int)^3 * antihydra_physical_floor_correction 8 3) mod 2^cut
      then 1 else 0)"
  using antihydra_first_three_safe antihydra_blank_physical_three
    antihydra_x15_dyadic_boundary_borrow[of 3 8 cut]
  by simp

theorem antihydra_blank_safe_dyadic_borrow:
  assumes safe: "antihydra_block_safe 8 0 n"
  shows "ah_section (-4-int n) (nat (antihydra_family_balance 8 0 n))
      (antihydra_family_orbit 8 n-4)
      ((ah_step ^^ (11 + literal_return_time 8 0 n)) ah_blank) \<and>
    ((10::int)^n * int (antihydra_family_orbit 8 n)) div 2^cut =
    ((15::int)^n * 8) div 2^cut -
    ((5::int)^n * antihydra_physical_floor_correction 8 n) div 2^cut -
    (if ((15::int)^n * 8) mod 2^cut <
      ((5::int)^n * antihydra_physical_floor_correction 8 n) mod 2^cut
      then 1 else 0)"
  using antihydra_blank_physical_summary(1)[OF safe]
    antihydra_x15_dyadic_boundary_borrow[of n 8 cut]
  by simp

lemma mahler_consecutive_odd_fractional_failure:
  fixes D :: nat and numerator denominator :: int
  assumes "D mod 2 = 1" "mahler_D_step D mod 2 = 1"
    "0 < denominator" "denominator \<le> 3 * numerator"
    "2 * numerator < denominator"
  shows "0 \<le> 3 * numerator - denominator \<and>
    2 * (3 * numerator - denominator) < denominator \<and>
    3 * (3 * numerator - denominator) < 2 * denominator"
  using assms(3-5) by arith

lemma mahler_single_valuation_odd_successor:
  assumes "(3 * D + 1) mod 4 = 2"
  shows "mahler_D_step D mod 2 = 1"
  using assms unfolding mahler_D_step_def by presburger

text \<open>The raw unit power has a forced five-primary factor. The
remaining phase is a dyadic residue and does not encode a physical floor
correction or a safety claim.\<close>

lemma antihydra_raw15_split_phase:
  fixes k w :: nat
  assumes "w \<le> k"
  shows "(15::nat)^k mod 10^w =
    5^w * ((3^k * 5^(k-w)) mod 2^w)"
proof -
  have factor: "(15::nat)^k = 5^w * (3^k * 5^(k-w))"
  proof -
    have split: "(15::nat)^k = 3^k * 5^k"
      using power_mult_distrib[of "3::nat" 5 k] by simp
    have sum: "w + (k-w) = k" using assms by arith
    have split5: "(5::nat)^w * 5^(k-w) = 5^k"
      by (simp only: power_add[symmetric] sum)
    have "(15::nat)^k = 3^k * (5^w * 5^(k-w))"
      by (simp only: split split5)
    also have "... = 5^w * (3^k * 5^(k-w))"
      by (simp only: mult_ac)
    finally show ?thesis .
  qed
  have base: "(10::nat)^w = 5^w * 2^w"
    using power_mult_distrib[of "5::nat" 2 w] by simp
  show ?thesis by (simp only: factor base mod_mult_mult1)
qed

lemma antihydra_raw15_half_flip_transport:
  fixes x y w :: nat
  assumes "w > 0" and phase: "y mod 2^w = (x + 2^(w-1)) mod 2^w"
  shows "(5^w * y) mod 10^w =
    (5^w * x + 5 * 10^(w-1)) mod 10^w"
proof -
  have base: "(10::nat)^w = 5^w * 2^w"
    using power_mult_distrib[of "5::nat" 2 w] by simp
  have lower: "(10::nat)^(w-1) = 5^(w-1) * 2^(w-1)"
    using power_mult_distrib[of "5::nat" 2 "w-1"] by simp
  have five: "(5::nat)^w = 5 * 5^(w-1)"
    using assms(1) by (cases w) simp_all
  have half: "(5::nat)^w * 2^(w-1) = 5 * 10^(w-1)"
    by (simp only: five lower mult.assoc)
  have joined: "(5::nat)^w*x + 5*10^(w-1) = 5^w*(x + 2^(w-1))"
    by (simp only: distrib_left half)
  show ?thesis using phase
    by (simp only: joined base mod_mult_mult1)
qed

ML \<open>
  val checked = @{thms antihydra_x15_three_bit_carry_stable
    antihydra_x15_three_bit_carry_fixed antihydra_signed_prefix_borrow
    antihydra_x15_dyadic_boundary_borrow antihydra_x15_dyadic_zero_prefix
    antihydra_x15_product_boundary_ports antihydra_product_carry_from_low_source
    antihydra_product_low_source_residue antihydra_x15_ordered_borrow_ports
    antihydra_blank_three_dyadic_borrow antihydra_blank_safe_dyadic_borrow
    mahler_consecutive_odd_fractional_failure
    mahler_single_valuation_odd_successor antihydra_raw15_split_phase
    antihydra_raw15_half_flip_transport};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Antihydra dyadic borrow refinement depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Antihydra dyadic borrow refinement proof" else ();
\<close>

end
