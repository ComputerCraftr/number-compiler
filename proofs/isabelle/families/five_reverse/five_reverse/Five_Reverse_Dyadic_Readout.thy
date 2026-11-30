theory Five_Reverse_Dyadic_Readout
  imports Five_Reverse_Reflected_H
begin

function five_half_digit_mask :: "nat \<Rightarrow> nat" where
  "five_half_digit_mask n =
    (if n < 10 then n div 2
     else (n mod 10) div 2 + 10 * five_half_digit_mask (n div 10))"
  by pat_completeness auto
termination
  by (relation "measure id") auto

declare five_half_digit_mask.simps [simp del]

lemma five_half_digit_affine:
  "5 * int (five_reflected_E n) = 250 * int n - 495 * int (five_half_digit_mask n)"
proof (induction n rule: less_induct)
  case (less n)
  have atom: "5 * int (((n mod 10) + 99 * ((n mod 10) mod 2)) div 2) =
    250 * int (n mod 10) - 495 * int ((n mod 10) div 2)"
  proof -
    have "n mod 10 = 0 \<or> n mod 10 = 1 \<or> n mod 10 = 2 \<or> n mod 10 = 3 \<or>
      n mod 10 = 4 \<or> n mod 10 = 5 \<or> n mod 10 = 6 \<or> n mod 10 = 7 \<or>
      n mod 10 = 8 \<or> n mod 10 = 9" by arith
    then show ?thesis by auto
  qed
  show ?case
  proof (cases "n < 10")
    case True
    have "five_reflected_E 0 = 0"
      by (simp add: five_reflected_E_def five_parity_mask.simps)
    then show ?thesis using atom True
      by (simp only: five_reflected_E_digit_equation[of n] five_half_digit_mask.simps[of n];
          simp)
  next
    case False
    have smaller: "n div 10 < n" using False by simp
    have split: "n = n mod 10 + 10 * (n div 10)"
      using div_mult_mod_eq[of n 10] by (simp add: algebra_simps)
    have half: "five_half_digit_mask n =
      (n mod 10) div 2 + 10 * five_half_digit_mask (n div 10)"
      using False by (simp only: five_half_digit_mask.simps[of n] if_False)
    have e: "five_reflected_E n = 10 * five_reflected_E (n div 10) +
      ((n mod 10) + 99 * ((n mod 10) mod 2)) div 2"
      by (rule five_reflected_E_digit_equation)
    have cast_split: "int n = int (n mod 10) + 10 * int (n div 10)"
      using arg_cong[where f=int, OF split]
      by (simp only: of_nat_add of_nat_mult of_nat_numeral)
    let ?digit = "n mod 10"
    let ?tail = "n div 10"
    have lhs: "5 * int (five_reflected_E n) =
      10 * (5 * int (five_reflected_E ?tail)) +
        5 * int ((?digit + 99 * (?digit mod 2)) div 2)"
      unfolding e by (simp add: algebra_simps)
    have rhs: "250 * int n - 495 * int (five_half_digit_mask n) =
      10 * (250 * int ?tail - 495 * int (five_half_digit_mask ?tail)) +
        (250 * int ?digit - 495 * int (?digit div 2))"
      unfolding half cast_split by (simp add: algebra_simps)
    show ?thesis unfolding lhs rhs less.IH[OF smaller] atom by (rule refl)
  qed
qed

theorem five_two_tick_dyadic_numerator:
  assumes width: "decimal_digit_count (five_reverse_step x) + shift =
    Suc (decimal_digit_count x)"
  shows "10^shift * int (five_reverse_step (five_reverse_step x)) =
    250 * int x - 495 * int (five_half_digit_mask x)"
proof -
  let ?first = "five_reverse_step x"
  have product: "five_fixed_reverse (Suc (decimal_digit_count x)) ?first =
      five_reflected_E x"
    using five_fixed_reverse_reflected_product[OF decimal_source_below_digit_power[of x], of 0]
    by (simp only: five_reverse_step_def five_fixed_reverse_decimal mult_zero_left Nat.add_0_right)
  have reflected: "five_reflected_E x = 10^shift * decimal_reverse ?first"
    using product five_fixed_reverse_padding[OF decimal_source_below_digit_power[of ?first], of shift]
    by (simp only: width five_fixed_reverse_decimal)
  show ?thesis using five_half_digit_affine[of x]
    by (simp add: reflected five_reverse_step_def algebra_simps)
qed

lemma five_exact_dyadic_truncation:
  fixes numerator quotient :: int
  assumes exact: "numerator = 2^shift * (5^shift * quotient)"
  shows "(numerator mod 2^(bits+shift)) div 2^shift =
    (5^shift * quotient) mod 2^bits"
proof -
  have modulus: "(2::int)^(bits+shift) = 2^shift * 2^bits"
    by (simp add: power_add mult.commute)
  show ?thesis unfolding exact modulus
    by (simp add: mod_mult_mult1)
qed

ML \<open>
  val checked = @{thms five_half_digit_affine five_two_tick_dyadic_numerator
    five_exact_dyadic_truncation};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "The five-reverse dyadic readout depends on an oracle";
\<close>

end
