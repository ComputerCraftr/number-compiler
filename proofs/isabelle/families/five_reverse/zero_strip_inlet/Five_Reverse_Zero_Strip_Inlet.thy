theory Five_Reverse_Zero_Strip_Inlet
  imports Five_Reverse_Zero_Strip_Reblock.Five_Reverse_Zero_Strip_Reblock
begin

text \<open>The finite inlet is obtained from the actual remaining reversed
source.  The clearance and physical width here authorize one source step
only; they do not certify a subsequent inlet or a repeated window.\<close>

lemma five_fixed_reverse_low_three:
  fixes n h :: nat
  shows "five_fixed_reverse (3+h) n =
    decimal_reverse_block3 n * 10^h + five_fixed_reverse h (n div 1000)"
proof -
  have width: "3+h = Suc (Suc (Suc h))" by simp
  have div100: "n div 10 div 10 = n div 100"
    using div_mult2_eq[of n 10 10] by simp
  have div1000: "n div 100 div 10 = n div 1000"
    using div_mult2_eq[of n 100 10] by simp
  show ?thesis
    unfolding width decimal_reverse_block3_def
    by (simp only: five_fixed_reverse.simps power_Suc div100 div1000;
        simp add: algebra_simps)
qed

lemma five_block3_low_tail:
  fixes n :: nat
  shows "decimal_reverse_block3 (n mod 1000) = decimal_reverse_block3 n"
proof -
  have split10: "n mod 1000 = 10*(n div 10 mod 100) + n mod 10"
    using mod_mult2_eq[of n 10 100] by simp
  have split100: "n mod 1000 = 100*(n div 100 mod 10) + n mod 100"
    using mod_mult2_eq[of n 100 10] by simp
  have div10: "n mod 1000 div 10 = n div 10 mod 100"
    by (subst split10, simp)
  have div100: "n mod 1000 div 100 = n div 100 mod 10"
    by (subst split100, simp)
  show ?thesis
    by (simp add: decimal_reverse_block3_def div10 div100 mod_mod_cancel)
qed

theorem five_stripped_source_inlet:
  fixes source n h :: nat
  assumes source: "source = 10*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h"
    and clearance: "4 \<le> h"
  defines "inlet \<equiv> (5 * five_fixed_reverse h (n div 1000)) div 10^h"
  shows "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    "inlet < 5"
    "five_reverse_step source div 10^h = 5 * decimal_reverse_block3 (n mod 1000) + inlet"
    "decimal_digit_count (five_reverse_step source) =
      (if 2 \<le> n mod 10 then h+4 else h+3)"
    "0 < h-1"
proof -
  have rev: "decimal_reverse n = decimal_reverse_block3 (n mod 1000) * 10^h +
      five_fixed_reverse h (n div 1000)"
    using five_fixed_reverse_low_three[where h=h and n=n] five_fixed_reverse_decimal[of n] width
    by (simp only: five_block3_low_tail)
  have tail: "five_fixed_reverse h (n div 1000) < 10^h"
    by (rule five_fixed_reverse_bound)
  have power: "0 < (10::nat)^h" by simp
  have scaled: "5 * five_fixed_reverse h (n div 1000) < 5 * 10^h"
    by (rule mult_strict_left_mono[OF tail]) simp
  have inlet: "inlet < 5"
    unfolding inlet_def using scaled power by (simp add: div_less_iff_less_mult)
  have product: "five_reverse_step source =
      (5 * decimal_reverse_block3 (n mod 1000)) * 10^h +
        5 * five_fixed_reverse h (n div 1000)"
    using five_decimal_reverse_trailing_zeros[OF positive, of 1] rev
    by (simp add: source five_reverse_step_def algebra_simps)
  have k: "decimal_digit_count n = Suc (2+h)" using width by simp
  show "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    by (rule five_one_zero_reblock(3)[OF source positive normalized])
  show "inlet < 5" by (rule inlet)
  show "five_reverse_step source div 10^h = 5 * decimal_reverse_block3 (n mod 1000) + inlet"
    unfolding product inlet_def using power by simp
  have stripped: "source = 10^1*n" using source by simp
  show "decimal_digit_count (five_reverse_step source) =
      (if 2 \<le> n mod 10 then h+4 else h+3)"
    using five_physical_first_width_from_stripped_source[OF stripped positive normalized k]
    by simp
  show "0 < h-1" using clearance by arith
qed

ML \<open>
  val checked = @{thms five_fixed_reverse_low_three five_block3_low_tail five_stripped_source_inlet};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted zero-strip source inlet";
\<close>

end
