theory Five_Reverse_H_Packed_Readout
  imports Five_Reverse.Five_Reverse_Point_Receiving
    "Shared_Carry_Dynamics.Reflected_E_Word"
    Five_Reverse.Five_Reverse_Reflected_H
begin

text \<open>The source is the finite padded H word, cropped at its actual
low-zero boundary before final multiplication. The output remains padded
at either end; there is no assumption of an infinite source or of native
implementation refinement.\<close>

lemma five_packed_input_carry:
  fixes a b :: nat
  assumes "a < 10" "b < 10"
  shows "(a+10*b) div 20 = b div 2"
proof -
  have quotient: "(a+10*b) div 10 = b"
    using assms(1) by (simp add: div_less)
  have split: "(a+10*b) div 20 = ((a+10*b) div 10) div 2"
    using div_mult2_eq[of "a+10*b" 10 2] by simp
  show ?thesis using split quotient by simp
qed

lemma five_packed_scale_digit:
  fixes x carry :: nat
  assumes small: "carry < 5"
  shows "(5*x+carry) mod 10 = 5*(x mod 2)+carry"
    "(5*x+carry) div 10 = x div 2"
proof -
  have quotient: "(5*x+carry) div 5 = x"
    using small by (simp add: div_less)
  have remainder: "(5*x+carry) mod 5 = carry"
    using small by simp
  have split_mod: "(5*x+carry) mod 10 =
      5 * ((5*x+carry) div 5 mod 2) + (5*x+carry) mod 5"
    using mod_mult2_eq[of "5*x+carry" 5 2] by simp
  have split_div: "(5*x+carry) div 10 = ((5*x+carry) div 5) div 2"
    using div_mult2_eq[of "5*x+carry" 5 2] by simp
  show "(5*x+carry) mod 10 = 5*(x mod 2)+carry"
    using split_mod quotient remainder by simp
  show "(5*x+carry) div 10 = x div 2"
    using split_div quotient by simp
qed

lemma five_packed_output_digits:
  fixes a b carry :: nat
  assumes "a < 10" "b < 10" "carry < 5"
  shows "(5*a+carry) mod 10 = 5*(a mod 2)+carry"
    "(5*b+(5*a+carry) div 10) mod 10 = 5*(b mod 2)+a div 2"
proof -
  have first_digit: "(5*a+carry) mod 10 = 5*(a mod 2)+carry"
    and quotient: "(5*a+carry) div 10 = a div 2"
    by (rule five_packed_scale_digit[OF assms(3)])+
  have small: "a div 2 < 5" using assms(1) by (simp add: div_less_iff_less_mult)
  show "(5*a+carry) mod 10 = 5*(a mod 2)+carry" by (rule first_digit)
  show "(5*b+(5*a+carry) div 10) mod 10 = 5*(b mod 2)+a div 2"
    using five_packed_scale_digit(1)[OF small, of b] by (simp only: quotient)
qed

theorem five_padded_H_packed_physical_digits:
  fixes source h physical :: "nat list" and steps j i current previous first second :: nat
    and D :: "nat \<Rightarrow> nat"
  assumes digits: "list_all (\<lambda>x. x < 10) source"
  defines "h \<equiv> reflected_trim_low (reflected_padded_H_iter 5 steps source)"
    and "physical \<equiv> reflected_trim_high (reflected_padded_multiply 5 h)"
    and "D \<equiv> reflected_padded_source h"
    and "current \<equiv> D (2*j) + 10 * D (2*j+1)"
    and "previous \<equiv> (if j=0 then 0 else D (2*j-2) + 10 * D (2*j-1))"
    and "first \<equiv> 5*(current mod 10) + previous div 20"
    and "second \<equiv> 5*(current div 10) + first div 10"
  shows "reflected_padded_source physical (2*j) = first mod 10"
    "reflected_padded_source physical (2*j+1) = second mod 10"
    "length physical \<le> i \<Longrightarrow> reflected_padded_source physical i = 0"
proof -
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have hdigits: "list_all (\<lambda>x. x < 10) h"
    unfolding h_def reflected_trim_low_def
    using reflected_padded_H_iter_decimal[OF factor digits, of steps]
    by (auto simp: list_all_iff dest: set_dropWhileD)
  have digit: "D i < 10" for i
    using hdigits unfolding D_def reflected_padded_source_def
    by (auto simp: list_all_iff)
  have current_low: "current mod 10 = D (2*j)"
    using digit[of "2*j"] unfolding current_def by simp
  have current_high: "current div 10 = D (2*j+1)"
    using digit[of "2*j"] unfolding current_def by simp
  have carry: "previous div 20 = (if j=0 then 0 else D (2*j-1) div 2)"
  proof (cases j)
    case 0 then show ?thesis by (simp add: previous_def)
  next
    case (Suc k)
    have index1: "2*j-2 = 2*k" and index2: "2*j-1 = 2*k+1"
      using Suc by simp_all
    have eq: "(D (2*k)+10*D (2*k+1)) div 20 = D (2*k+1) div 2"
      by (rule five_packed_input_carry[OF digit digit])
    show ?thesis using eq Suc index1 index2 by (simp add: previous_def)
  qed
  have small: "previous div 20 < 5"
  proof (cases j)
    case 0 then show ?thesis by (simp add: previous_def)
  next
    case (Suc k)
    have "D (2*j-1) div 2 < 5" using digit[of "2*j-1"] by arith
    then show ?thesis using carry Suc by simp
  qed
  have low: "reflected_padded_source physical (2*j) =
      5*(D (2*j) mod 2) + (if j=0 then 0 else D (2*j-1) div 2)"
    using reflected_padded_multiply_M_source[OF factor hdigits, of "2*j"]
    by (simp add: physical_def five_point_padded_trim D_def[symmetric]
      reflected_M_digit_def reflected_previous_def)
  have high: "reflected_padded_source physical (2*j+1) =
      5*(D (2*j+1) mod 2) + D (2*j) div 2"
    using reflected_padded_multiply_M_source[OF factor hdigits, of "2*j+1"]
    by (simp add: physical_def five_point_padded_trim D_def[symmetric]
      reflected_M_digit_def reflected_previous_def)
  note arithmetic = five_packed_output_digits[OF digit[of "2*j"] digit[of "2*j+1"] small]
  show "reflected_padded_source physical (2*j) = first mod 10"
    using low arithmetic(1) carry by (simp only: first_def current_low)
  show "reflected_padded_source physical (2*j+1) = second mod 10"
    using high arithmetic(2) by (simp only: second_def first_def current_low current_high)
  show "length physical \<le> i \<Longrightarrow> reflected_padded_source physical i = 0"
    by (simp add: reflected_padded_source_def)
qed

text \<open>Independently, the even physical clock fixes the value from the
scalar H inlet. An implementation must still prove that its issued cell
word has the normalized H value; the digit theorem does not assume that
unproved relation.\<close>

theorem five_physical_even_H_value:
  assumes digits: "reflected_decimal seed"
    and canonical: "reflected_trim_high seed = seed"
  shows "decimal_lsd_value ((reflected_physical_word 5 ^^ (2*t+2)) seed) =
    5 * five_reflected_normalize
      (five_reflected_H_iter t (five_reflected_E (decimal_lsd_value seed)))"
proof -
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have clock: "decimal_lsd_value ((reflected_physical_word 5 ^^ (2*t+2)) seed) =
      ((\<lambda>x. 5 * decimal_reverse x) ^^ (2*t+2)) (decimal_lsd_value seed)"
    by (rule reflected_physical_clock_value[OF factor digits canonical])
  show ?thesis using clock five_reflected_orbit_even[of t "decimal_lsd_value seed"]
    by (simp only: five_reverse_funpow_orbit)
qed

theorem five_packed_H_twelve_tick_band:
  fixes source seed :: "nat list" and start count :: nat
  assumes digits: "reflected_decimal source" and seed_digits: "reflected_decimal seed"
    and canonical: "reflected_trim_high seed = seed"
    and inlet: "decimal_lsd_value
        (reflected_trim_low (reflected_padded_H_iter 5 5 source)) =
      five_reflected_normalize
        (five_reflected_H_iter 5 (five_reflected_E (decimal_lsd_value seed)))"
  shows "map (\<lambda>i. reflected_padded_source
      (reflected_trim_high (reflected_padded_multiply 5
        (reflected_trim_low (reflected_padded_H_iter 5 5 source)))) (start+i)) [0..<count] =
    map (\<lambda>i. reflected_padded_source
      ((reflected_physical_word 5 ^^ 12) seed) (start+i)) [0..<count]"
proof -
  let ?h = "reflected_trim_low (reflected_padded_H_iter 5 5 source)"
  let ?out = "reflected_trim_high (reflected_padded_multiply 5 ?h)"
  let ?physical = "(reflected_physical_word 5 ^^ 12) seed"
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have hdigits: "reflected_decimal ?h"
    unfolding reflected_trim_low_def
    using reflected_padded_H_iter_decimal[OF factor digits, of 5]
    by (auto simp: list_all_iff dest: set_dropWhileD)
  have product_digits: "reflected_decimal (reflected_padded_multiply 5 ?h)"
    by (rule reflected_padded_multiply_decimal[OF factor hdigits])
  have out_digits: "reflected_decimal ?out"
    using product_digits unfolding reflected_trim_high_def
    by (auto simp: list_all_iff dest: set_dropWhileD)
  have physical_digits: "reflected_decimal ((reflected_physical_word 5 ^^ n) seed)" for n
    using seed_digits by (induction n) (simp_all add: funpow.simps five_point_physical_decimal)
  have same_value: "decimal_lsd_value ?out = decimal_lsd_value ?physical"
    using inlet five_physical_even_H_value[OF seed_digits canonical, where t=5]
    by (simp only: reflected_trim_high_value reflected_padded_multiply_value; simp)
  have same: "reflected_padded_source ?out i = reflected_padded_source ?physical i" for i
  proof -
    have left: "five_point_digit (decimal_lsd_value ?out) i = reflected_padded_source ?out i"
      by (rule five_point_word_digit[OF out_digits])
    have right: "five_point_digit (decimal_lsd_value ?physical) i = reflected_padded_source ?physical i"
      by (rule five_point_word_digit[OF physical_digits[of 12]])
    show ?thesis using left right same_value by simp
  qed
  show ?thesis by (simp only: same)
qed

text \<open>The even physical inlet is the padded E word of the actual
canonical source. The equality below follows by comparing the two existing
physical orbit theorems, including low normalization before final multiply.\<close>

theorem five_padded_even_scalar_inlet:
  fixes seed :: "nat list" and t :: nat
  assumes digits: "reflected_decimal seed"
    and canonical: "reflected_trim_high seed = seed"
  shows "decimal_lsd_value (reflected_trim_low
      (reflected_padded_H_iter 5 t (reflected_padded_E 5 seed))) =
    five_reflected_normalize
      (five_reflected_H_iter t (five_reflected_E (decimal_lsd_value seed)))"
proof -
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have word: "(reflected_physical_word 5 ^^ (2*t+2)) seed =
      reflected_emit 5 (reflected_padded_H_iter 5 t (reflected_padded_E 5 seed))"
    by (rule reflected_even_endpoint[OF factor digits])
  have padded: "decimal_lsd_value ((reflected_physical_word 5 ^^ (2*t+2)) seed) =
      5 * decimal_lsd_value (reflected_trim_low
        (reflected_padded_H_iter 5 t (reflected_padded_E 5 seed)))"
    using arg_cong[OF word, where f=decimal_lsd_value]
    by (simp only: reflected_emit_def reflected_trim_high_value reflected_padded_multiply_value)
  have scalar: "decimal_lsd_value ((reflected_physical_word 5 ^^ (2*t+2)) seed) =
      5 * five_reflected_normalize
        (five_reflected_H_iter t (five_reflected_E (decimal_lsd_value seed)))"
    by (rule five_physical_even_H_value[OF digits canonical])
  show ?thesis using padded scalar by simp
qed

corollary five_padded_even_inlet_twelve_tick_band:
  fixes seed :: "nat list" and start count :: nat
  assumes digits: "reflected_decimal seed"
    and canonical: "reflected_trim_high seed = seed"
  shows "map (\<lambda>i. reflected_padded_source
      (reflected_trim_high (reflected_padded_multiply 5
        (reflected_trim_low (reflected_padded_H_iter 5 5 (reflected_padded_E 5 seed)))))
      (start+i)) [0..<count] =
    map (\<lambda>i. reflected_padded_source
      ((reflected_physical_word 5 ^^ 12) seed) (start+i)) [0..<count]"
proof -
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have inlet_digits: "reflected_decimal (reflected_padded_E 5 seed)"
    by (rule reflected_padded_E_decimal[OF factor digits])
  have inlet: "decimal_lsd_value
      (reflected_trim_low (reflected_padded_H_iter 5 5 (reflected_padded_E 5 seed))) =
    five_reflected_normalize
      (five_reflected_H_iter 5 (five_reflected_E (decimal_lsd_value seed)))"
    by (rule five_padded_even_scalar_inlet[OF digits canonical])
  show ?thesis by (rule five_packed_H_twelve_tick_band[OF inlet_digits digits canonical inlet])
qed

ML \<open>
  val checked = @{thms five_packed_input_carry five_packed_scale_digit five_packed_output_digits
    five_padded_H_packed_physical_digits five_physical_even_H_value
    five_packed_H_twelve_tick_band five_padded_even_scalar_inlet
    five_padded_even_inlet_twelve_tick_band};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted packed H readout";
\<close>

end
