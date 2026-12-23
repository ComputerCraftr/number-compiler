theory Five_Reverse_Physical_Prefix_Bridge
  imports Five_Reverse.Five_Reverse_Reflected_H
begin

text \<open>Fixed reversal concatenates in reverse order. The low tail
must fit its declared width; it may contain any number of leading zeroes.\<close>

lemma five_fixed_reverse_four_prefix:
  fixes q t h :: nat
  assumes "t < 10^h"
  shows "five_fixed_reverse (4+h) (q * 10^h+t) =
    10^4 * five_fixed_reverse h t + five_fixed_reverse 4 q"
  using assms
proof (induction h arbitrary: t)
  case 0
  then have "t = 0" by simp
  then show ?case by simp
next
  case (Suc h)
  have small: "t div 10 < 10^h"
    using Suc.prems by (simp add: power_Suc div_less_iff_less_mult mult.commute)
  have quotient: "(q * 10^(Suc h)+t) div 10 = q*10^h + t div 10"
    by (simp add: power_Suc algebra_simps)
  have digit: "(q * 10^(Suc h)+t) mod 10 = t mod 10"
  proof -
    have multiple: "q * 10^(Suc h) = (q * 10^h) * 10"
      by (simp add: power_Suc algebra_simps)
    show ?thesis by (simp only: multiple add.commute mod_mult_self1)
  qed
  have rec: "five_fixed_reverse (4+h) (q*10^h+t div 10) =
      10^4 * five_fixed_reverse h (t div 10) + five_fixed_reverse 4 q"
    by (rule Suc.IH[OF small])
  have step: "five_fixed_reverse (4+Suc h) (q*10^(Suc h)+t) =
      ((q*10^(Suc h)+t) mod 10)*10^(4+h) +
        five_fixed_reverse (4+h) ((q*10^(Suc h)+t) div 10)"
    using five_fixed_reverse.simps(2)[of "4+h" "q*10^(Suc h)+t"] by simp
  have tail_step: "five_fixed_reverse (Suc h) t =
      (t mod 10)*10^h + five_fixed_reverse h (t div 10)"
    by (rule five_fixed_reverse.simps(2))
  show ?case
    using step rec digit quotient tail_step by (simp add: power_add algebra_simps)
qed

lemma five_decimal_reverse_trailing_zeros:
  assumes "n > 0"
  shows "decimal_reverse (10^z*n) = decimal_reverse n"
  using assms
proof (induction z)
  case 0
  then show ?case by simp
next
  case (Suc z)
  have positive: "0 < 10^z*n" using Suc.prems by simp
  have step: "decimal_reverse (10*(10^z*n)) = decimal_reverse (10^z*n)"
    using positive by (subst decimal_reverse.simps) simp
  show ?case using Suc.IH[OF Suc.prems] step
    by (simp add: power_Suc mult.assoc)
qed

lemma five_physical_raw_source_alignment:
  fixes n q t h z :: nat
  assumes source: "source = 10^z*n"
      and positive: "0 < n"
      and split: "n = q * 10^h+t"
      and tail: "t < 10^h"
      and width: "decimal_digit_count n = 4+h"
      and prefix: "q = 10*p+r"
  shows "decimal_reverse source mod 10000 = five_fixed_reverse 4 (10*p+r)"
proof -
  have fixed: "five_fixed_reverse (4+h) n = decimal_reverse n"
    using five_fixed_reverse_decimal[of n] width by simp
  have rev: "decimal_reverse n =
      10^4 * five_fixed_reverse h t + five_fixed_reverse 4 q"
    using five_fixed_reverse_four_prefix[OF tail, of q] fixed split by simp
  have bound: "five_fixed_reverse 4 q < 10000"
    using five_fixed_reverse_bound[of 4 q] by simp
  show ?thesis
    using five_decimal_reverse_trailing_zeros[OF positive, of z] rev bound
    by (simp add: source prefix)
qed

text \<open>The physical border uses the padded four-digit chart.\<close>

definition five_physical_prefix_border :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_physical_prefix_border p r = 5*r*1000 + 5*five_fixed_reverse 3 p"

lemma five_physical_prefix_border_bound:
  assumes "r < 2"
  shows "five_physical_prefix_border p r < 10000"
proof -
  have "five_fixed_reverse 3 p < 1000"
    using five_fixed_reverse_bound[of 3 p] by simp
  with assms show ?thesis
    unfolding five_physical_prefix_border_def by arith
qed

lemma five_physical_prefix_low_border:
  assumes inlet: "r < 2"
      and alignment: "decimal_reverse source mod 10000 =
        five_fixed_reverse 4 (10*p+r)"
  shows "five_reverse_step source mod 10000 = five_physical_prefix_border p r"
proof -
  have r: "r < 10" using inlet by simp
  have four: "five_fixed_reverse 4 (10*p+r) =
      r*1000 + five_fixed_reverse 3 p"
  proof -
    have digit: "(10*p+r) mod 10 = r"
      using r by (simp add: add.commute)
    have quotient: "(10*p+r) div 10 = p"
      using r by (simp add: add.commute)
    have step: "five_fixed_reverse 4 (10*p+r) =
        ((10*p+r) mod 10)*1000 + five_fixed_reverse 3 ((10*p+r) div 10)"
      using five_fixed_reverse.simps(2)[of 3 "10*p+r"] by simp
    show ?thesis by (simp only: step digit quotient)
  qed
  have border: "5 * (decimal_reverse source mod 10000) =
      five_physical_prefix_border p r"
    using alignment four by (simp add: five_physical_prefix_border_def algebra_simps)
  have bound: "five_physical_prefix_border p r < 10000"
    by (rule five_physical_prefix_border_bound[OF inlet])
  have reduced: "(5 * decimal_reverse source) mod 10000 =
      (5 * (decimal_reverse source mod 10000)) mod 10000"
    by (rule mod_mult_right_eq[symmetric])
  show ?thesis
    unfolding five_reverse_step_def reduced border
    by (rule mod_less[OF bound])
qed

theorem five_physical_low_border_from_raw_source:
  fixes n q t h z :: nat
  assumes "source = 10^z*n" "0 < n" "n = q*10^h+t" "t < 10^h"
      "decimal_digit_count n = 4+h" "q = 10*p+r" "r < 2"
  shows "five_reverse_step source mod 10000 = five_physical_prefix_border p r"
  by (rule five_physical_prefix_low_border[OF assms(7)
      five_physical_raw_source_alignment[OF assms(1-6)]])

ML \<open>
  val checked = @{thms five_fixed_reverse_four_prefix
    five_decimal_reverse_trailing_zeros five_physical_raw_source_alignment
    five_physical_prefix_border_bound five_physical_prefix_low_border
    five_physical_low_border_from_raw_source};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Physical prefix bridge depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped physical prefix bridge proof" else ();
\<close>

end
