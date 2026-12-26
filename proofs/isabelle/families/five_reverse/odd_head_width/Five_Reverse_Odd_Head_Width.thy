theory Five_Reverse_Odd_Head_Width
  imports Five_Reverse_Zero_Strip_Inlet.Five_Reverse_Zero_Strip_Inlet
begin

text \<open>An authenticated odd leading digit forces the next product to
end in five.  The following step then gains one decimal digit.  This is a
finite source fact, not a repeatable return action.\<close>

theorem five_odd_head_next_growth:
  fixes x k digit :: nat
  assumes positive: "0 < digit" and decimal: "digit < 10" and odd: "odd digit"
    and bounds: "digit * 10^k \<le> x" "x < (digit+1) * 10^k"
  shows "five_reverse_step x mod 10 = 5"
    "decimal_digit_count (five_reverse_step (five_reverse_step x)) =
      Suc (decimal_digit_count (five_reverse_step x))"
proof -
  have rev: "decimal_reverse x mod 10 = digit"
    by (rule five_reverse_units_from_head[OF positive decimal bounds])
  obtain j where digit: "digit = 2*j+1" using odd by (rule oddE)
  have cases: "digit = 1 \<or> digit = 3 \<or> digit = 5 \<or> digit = 7 \<or> digit = 9"
    using digit decimal by arith
  have product: "(5 * decimal_reverse x) mod 10 =
      (5 * (decimal_reverse x mod 10)) mod 10"
    by (rule mod_mult_right_eq[symmetric])
  have reduced: "(5 * decimal_reverse x) mod 10 = (5 * digit) mod 10"
    by (rule trans[OF product]) (simp only: rev)
  have five: "(5 * digit) mod 10 = 5"
    using cases by (elim disjE; simp)
  have last: "five_reverse_step x mod 10 = 5"
    unfolding five_reverse_step_def by (rule trans[OF reduced five])
  show "five_reverse_step x mod 10 = 5" by (rule last)
  have nonzero: "0 < five_reverse_step x" using last by (cases "five_reverse_step x") auto
  obtain h where width: "decimal_digit_count (five_reverse_step x) = Suc h"
    using decimal_digit_count_positive[of "five_reverse_step x"] by (cases "decimal_digit_count (five_reverse_step x)") auto
  have source: "five_reverse_step x = 10^0 * five_reverse_step x" by simp
  have normalized: "five_reverse_step x mod 10 \<noteq> 0" using last by simp
  show "decimal_digit_count (five_reverse_step (five_reverse_step x)) =
      Suc (decimal_digit_count (five_reverse_step x))"
    using five_physical_first_width_from_stripped_source[OF source nonzero normalized width] last width
    by simp
qed

lemma five_odd_head_positive_control:
  "decimal_digit_count (five_reverse_step (five_reverse_step 3165250410)) =
    Suc (decimal_digit_count (five_reverse_step 3165250410))"
proof -
  have positive: "0 < (3::nat)" by simp
  have decimal: "(3::nat) < 10" by simp
  have odd: "odd (3::nat)" by simp
  have bounds: "3 * 10^9 \<le> (3165250410::nat)" "(3165250410::nat) < (3+1) * 10^9"
    by simp_all
  show ?thesis by (rule five_odd_head_next_growth(2)[OF positive decimal odd bounds])
qed

ML \<open>
  val checked = @{thms five_odd_head_next_growth five_odd_head_positive_control};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted odd-head width";
\<close>

end
