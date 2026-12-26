theory Five_Reverse_Physical_Prefix_Second_Step
  imports Five_Reverse_Physical_Prefix_Width.Five_Reverse_Physical_Prefix_Width
    Five_Reverse_Prefix_Guard_Check.Five_Reverse_Prefix_Guard
begin

text \<open>This finite source split does not issue a continuation or assert a
periodic driver. The carried value is the actual unknown exterior contribution;
the bound covers every possible carry without identifying it.\<close>

lemma five_fixed_reverse_low_block:
  fixes q t w k :: nat
  assumes "t < 10^k"
  shows "five_fixed_reverse (w+k) (q*10^k+t) =
    10^w * five_fixed_reverse k t + five_fixed_reverse w q"
  using assms
proof (induction k arbitrary: t)
  case 0
  then have "t=0" by simp
  then show ?case by simp
next
  case (Suc k)
  have small: "t div 10 < 10^k"
    using Suc.prems by (simp add: power_Suc div_less_iff_less_mult mult.commute)
  have quotient: "(q*10^(Suc k)+t) div 10 = q*10^k + t div 10"
    by (simp add: power_Suc algebra_simps)
  have digit: "(q*10^(Suc k)+t) mod 10 = t mod 10"
  proof -
    have multiple: "q*10^(Suc k) = (q*10^k)*10"
      by (simp add: power_Suc algebra_simps)
    show ?thesis by (simp only: multiple add.commute mod_mult_self1)
  qed
  have rec: "five_fixed_reverse (w+k) (q*10^k+t div 10) =
      10^w * five_fixed_reverse k (t div 10) + five_fixed_reverse w q"
    by (rule Suc.IH[OF small])
  have step: "five_fixed_reverse (w+Suc k) (q*10^(Suc k)+t) =
      ((q*10^(Suc k)+t) mod 10)*10^(w+k) +
        five_fixed_reverse (w+k) ((q*10^(Suc k)+t) div 10)"
    using five_fixed_reverse.simps(2)[of "w+k" "q*10^(Suc k)+t"] by simp
  have tail_step: "five_fixed_reverse (Suc k) t =
      (t mod 10)*10^k + five_fixed_reverse k (t div 10)"
    by (rule five_fixed_reverse.simps(2))
  show ?case
    using step rec digit quotient tail_step by (simp add: power_add algebra_simps)
qed

lemma five_physical_second_step_split:
  fixes y border h :: nat
  assumes width: "decimal_digit_count y = 4+h"
      and low: "y mod 10000 = border"
  obtains carry rest where "carry < 5" "rest < 10^h"
    "five_reverse_step y =
      (5*five_fixed_reverse 4 border+carry)*10^h+rest"
proof -
  let ?q = "y div 10000"
  let ?tail = "five_fixed_reverse h ?q"
  let ?carry = "(5*?tail) div 10^h"
  let ?rest = "(5*?tail) mod 10^h"
  have border: "border < 10^4" using low by simp
  have split: "y = ?q*10^4+border"
    using div_mult_mod_eq[of y 10000] low by (simp add: mult.commute)
  have reverse: "decimal_reverse y = five_fixed_reverse 4 border*10^h+?tail"
    using five_fixed_reverse_low_block[OF border, of h ?q]
      five_fixed_reverse_decimal[of y] split width
    by (simp add: add.commute mult.commute)
  have tail: "?tail < 10^h" by (rule five_fixed_reverse_bound)
  have positive: "0 < (10::nat)^h" by simp
  have scaled: "5*?tail < 5*10^h" using tail by arith
  have carry: "?carry < 5"
    using scaled positive by (simp add: div_less_iff_less_mult)
  have rest: "?rest < 10^h" by simp
  have division: "5*?tail = ?carry*10^h+?rest"
    using div_mult_mod_eq[of "5*?tail" "10^h"] by (simp add: mult.commute)
  have result: "five_reverse_step y =
      (5*five_fixed_reverse 4 border+?carry)*10^h+?rest"
    unfolding five_reverse_step_def
    by (rule five_prefix_multiply_split[OF reverse division])
  show thesis by (rule that[OF carry rest result])
qed

text \<open>The fourth source digit is an arbitrary decimal digit. In the
first physical low border its contribution is retained only modulo two.\<close>

lemma five_physical_low_border_decimal_digit:
  fixes source n q t z p r k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n"
    and split: "n = q*10^k+t" and tail: "t < 10^k"
    and width: "decimal_digit_count n = 4+k" and prefix: "q = 10*p+r"
    and digit: "r < 10"
  shows "five_reverse_step source mod 10000 = five_physical_prefix_border p (r mod 2)"
proof -
  have alignment: "decimal_reverse source mod 10000 = five_fixed_reverse 4 (10*p+r)"
    by (rule five_physical_raw_source_alignment[OF source positive split tail width prefix])
  have low: "(10*p+r) mod 10 = r" using digit by (simp add: add.commute)
  have high: "(10*p+r) div 10 = p" using digit by (simp add: add.commute)
  have reversed: "five_fixed_reverse 4 (10*p+r) = r*1000 + five_fixed_reverse 3 p"
    using five_fixed_reverse.simps(2)[of 3 "10*p+r"]
    by (simp only: low high; simp)
  have parity: "r = 2*(r div 2) + r mod 2"
    using div_mult_mod_eq[of r 2] by (simp add: mult.commute)
  have scaled: "5 * five_fixed_reverse 4 (10*p+r) =
      (r div 2)*10000 + five_physical_prefix_border p (r mod 2)"
    unfolding reversed five_physical_prefix_border_def
    using parity by (simp only: algebra_simps; linarith)
  have bound: "five_physical_prefix_border p (r mod 2) < 10000"
    by (rule five_physical_prefix_border_bound) simp
  have reduced: "(5 * decimal_reverse source) mod 10000 =
      (5 * (decimal_reverse source mod 10000)) mod 10000"
    by (rule mod_mult_right_eq[symmetric])
  show ?thesis unfolding five_reverse_step_def reduced alignment scaled
    using bound by simp
qed

theorem five_source_prefix_second_step_carry:
  fixes source n q t h z p r k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n"
      and split: "n = q*10^k+t" and tail: "t < 10^k"
      and width: "decimal_digit_count n = 4+k" and prefix: "q = 10*p+r"
      and inlet: "r < 10"
      and first_width: "decimal_digit_count (five_reverse_step source) = 4+h"
  shows "\<exists>carry<5. \<exists>rest<10^h.
    five_reverse_step (five_reverse_step source) =
      (5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry)*10^h+rest"
proof -
  have border: "five_reverse_step source mod 10000 = five_physical_prefix_border p (r mod 2)"
    by (rule five_physical_low_border_decimal_digit
        [OF source positive split tail width prefix inlet])
  obtain carry rest where "carry < 5" "rest < 10^h"
    "five_reverse_step (five_reverse_step source) =
      (5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry)*10^h+rest"
    by (rule five_physical_second_step_split[OF first_width border]) blast
  then show ?thesis by blast
qed

text \<open>The physical quotient identifies the unique carry alternative.
A zero high part is excluded explicitly because its decimal width is not
determined by the bounded remainder.\<close>

lemma five_prefix_positive_high_width:
  fixes high rest h :: nat
  assumes positive: "0 < high" and rest: "rest < 10^h"
  shows "decimal_digit_count (high * 10^h + rest) = decimal_digit_count high + h"
proof -
  let ?d = "decimal_digit_count high"
  have dpos: "0 < ?d" by (rule decimal_digit_count_positive)
  have lower_high: "10^(?d-1) \<le> high"
    by (rule ten_power_digit_count_predecessor_le[OF positive])
  have upper_high: "high < 10^?d" by (rule decimal_source_below_digit_power)
  have lower_mult: "10^(?d-1) * 10^h \<le> high * 10^h"
    by (rule mult_le_mono1[OF lower_high])
  have lower: "10^((?d-1)+h) \<le> high * 10^h + rest"
    by (subst power_add, rule order_trans[OF lower_mult], rule le_add1)
  have successor_bound: "high + 1 \<le> 10^?d" using upper_high by arith
  have upper_mult: "(high+1) * 10^h \<le> 10^?d * 10^h"
    by (rule mult_le_mono1[OF successor_bound])
  have upper_partial: "high*10^h+rest < (high+1)*10^h"
    using rest by (simp only: distrib_right mult_1_left add_less_cancel_left)
  have exponent: "Suc ((?d-1)+h) = ?d+h" using dpos by arith
  have upper: "high*10^h+rest < 10^(Suc ((?d-1)+h))"
    by (subst exponent, subst power_add, rule less_le_trans[OF upper_partial upper_mult])
  have width: "decimal_digit_count (high*10^h+rest) = Suc ((?d-1)+h)"
    by (rule five_decimal_count_between_powers[OF lower upper])
  show ?thesis by (rule trans[OF width exponent])
qed

theorem five_source_prefix_ordered_carry:
  fixes source n q t h z p r k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n"
      and split: "n = q*10^k+t" and tail: "t < 10^k"
      and width: "decimal_digit_count n = 4+k" and prefix: "q = 10*p+r"
      and digit: "r < 10"
      and first_width: "decimal_digit_count (five_reverse_step source) = 4+h"
      and nonzero: "0 < five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))"
  shows "\<exists>carry<5. \<exists>rest<10^h.
    five_reverse_step (five_reverse_step source) =
      (5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry)*10^h+rest \<and>
    five_reverse_step (five_reverse_step source) div 10^h =
      5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry \<and>
    five_reverse_step (five_reverse_step source) mod 10^h = rest \<and>
    decimal_digit_count (five_reverse_step (five_reverse_step source)) =
      decimal_digit_count (5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry)+h \<and>
    (\<forall>other<5. five_reverse_step (five_reverse_step source) div 10^h =
      5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+other \<longleftrightarrow>
      other = carry)"
proof -
  obtain carry rest where carry: "carry < 5" and rest: "rest < 10^h"
    and result: "five_reverse_step (five_reverse_step source) =
      (5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry)*10^h+rest"
    using five_source_prefix_second_step_carry[OF source positive split tail width prefix digit first_width]
    by blast
  let ?high = "5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+carry"
  have high: "0 < ?high" using nonzero by simp
  have digit_width: "decimal_digit_count (five_reverse_step (five_reverse_step source)) =
      decimal_digit_count ?high+h"
    unfolding result by (rule five_prefix_positive_high_width[OF high rest])
  have quotient: "five_reverse_step (five_reverse_step source) div 10^h = ?high"
    unfolding result using rest by (simp add: add.commute)
  have remainder: "five_reverse_step (five_reverse_step source) mod 10^h = rest"
    unfolding result using rest by (simp add: add.commute)
  have unique: "\<forall>other<5. five_reverse_step (five_reverse_step source) div 10^h =
      5*five_fixed_reverse 4 (five_physical_prefix_border p (r mod 2))+other \<longleftrightarrow>
      other = carry"
    using quotient by auto
  show ?thesis using carry rest result quotient remainder digit_width unique by blast
qed

lemma five_fixed_reverse_258: "five_fixed_reverse 3 258 = 852"
  using five_fixed_reverse_decimal[of 258]
  by (simp add: decimal_reverse.simps decimal_digit_count.simps)

lemma five_source_fourth_digit_parity_example:
  "five_reverse_step 2580123 mod 10000 = five_physical_prefix_border 258 (0 mod 2)"
  "five_reverse_step 2589123 mod 10000 = five_physical_prefix_border 258 (9 mod 2)"
  "five_reverse_step 2580123 mod 10000 \<noteq> five_reverse_step 2589123 mod 10000"
  by (simp_all add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps
      five_physical_prefix_border_def five_fixed_reverse_258)

ML \<open>
  val checked = @{thms five_fixed_reverse_low_block five_physical_second_step_split
    five_physical_low_border_decimal_digit five_source_prefix_second_step_carry
    five_prefix_positive_high_width five_source_prefix_ordered_carry
    five_source_fourth_digit_parity_example};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Physical second-step split depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped physical second-step split" else ();
\<close>

end
