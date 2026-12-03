theory Antihydra_Dyadic_Borrow_Refinement
  imports Antihydra_Diagonal_Carry_Refinement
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

ML \<open>
  val checked = @{thms antihydra_x15_three_bit_carry_stable
    antihydra_x15_three_bit_carry_fixed antihydra_signed_prefix_borrow
    antihydra_x15_dyadic_boundary_borrow antihydra_x15_dyadic_zero_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Antihydra dyadic borrow refinement depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Antihydra dyadic borrow refinement proof" else ();
\<close>

end
