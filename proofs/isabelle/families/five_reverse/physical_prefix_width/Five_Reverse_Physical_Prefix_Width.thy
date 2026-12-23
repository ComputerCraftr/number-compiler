theory Five_Reverse_Physical_Prefix_Width
  imports Five_Reverse_Physical_Prefix_Bridge.Five_Reverse_Physical_Prefix_Bridge
begin

text \<open>This first-step physical width law binds an actual source after
decimal zero stripping. The high-digit decomposition remains a premise;
the theorem does not assert repeated admission or a second-step width.\<close>

lemma five_decimal_count_between_powers:
  fixes n k :: nat
  assumes lower: "10^k \<le> n" and upper: "n < 10^(Suc k)"
  shows "decimal_digit_count n = Suc k"
proof -
  let ?d = "decimal_digit_count n"
  have power_positive: "0 < (10::nat)^k" by simp
  have positive: "0 < n" using lower power_positive by arith
  have above: "n < 10^?d" by (rule decimal_source_below_digit_power)
  have below: "10^(?d-1) \<le> n"
    by (rule ten_power_digit_count_predecessor_le[OF positive])
  have first: "k < ?d"
  proof (rule ccontr)
    assume "\<not> k < ?d"
    then have "?d \<le> k" by simp
    then have "(10::nat)^?d \<le> 10^k"
      by (rule power_increasing) simp
    with lower above show False by arith
  qed
  have second: "?d \<le> Suc k"
  proof (rule ccontr)
    assume "\<not> ?d \<le> Suc k"
    then have "Suc k \<le> ?d-1" by arith
    then have "(10::nat)^(Suc k) \<le> 10^(?d-1)"
      by (rule power_increasing) simp
    with below upper show False by arith
  qed
  show ?thesis using first second by arith
qed

lemma five_scaled_leading_digit_width:
  fixes a t k :: nat
  assumes digit: "1 \<le> a" "a < 10"
      and tail: "t < 10^k"
  shows "decimal_digit_count (5 * (a*10^k+t)) =
    (if 2 \<le> a then Suc (Suc k) else Suc k)"
proof -
  have place: "0 < (10::nat)^k" by simp
  have digits: "a \<in> {1,2,3,4,5,6,7,8,9}"
    using digit by (simp; arith)
  show ?thesis
proof (cases "2 \<le> a")
  case True
  have lower: "10^(Suc k) \<le> 5*(a*10^k+t)"
    using digits True place by (auto simp: power_Suc; linarith)
  have upper: "5*(a*10^k+t) < 10^(Suc (Suc k))"
    using digits tail place by (auto simp: power_Suc; linarith)
  show ?thesis using five_decimal_count_between_powers[OF lower upper] True by simp
next
  case False
  then have a: "a = 1" using digit by arith
  have lower: "10^k \<le> 5*(a*10^k+t)"
    by (subst a, simp; linarith)
  have upper: "5*(a*10^k+t) < 10^(Suc k)"
    by (subst a, insert tail place, simp add: power_Suc; linarith)
  show ?thesis using five_decimal_count_between_powers[OF lower upper] False by simp
qed
qed

theorem five_physical_first_width_after_zero_stripping:
  fixes source n z a t k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n"
      and reversed: "decimal_reverse n = a*10^k+t"
      and digit: "1 \<le> a" "a < 10" and tail: "t < 10^k"
  shows "decimal_digit_count (five_reverse_step source) =
    (if 2 \<le> a then Suc (Suc k) else Suc k)"
  using five_decimal_reverse_trailing_zeros[OF positive, of z]
    five_scaled_leading_digit_width[OF digit tail] source reversed
  by (simp add: five_reverse_step_def)

theorem five_physical_first_width_from_stripped_source:
  fixes source n z k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n"
      and normalized: "n mod 10 \<noteq> 0"
      and width: "decimal_digit_count n = Suc k"
  shows "decimal_digit_count (five_reverse_step source) =
    (if 2 \<le> n mod 10 then Suc (Suc k) else Suc k)"
proof -
  have reversed: "decimal_reverse n =
      (n mod 10)*10^k + five_fixed_reverse k (n div 10)"
    using five_fixed_reverse_decimal[of n] width
      five_fixed_reverse.simps(2)[of k n] by simp
  have digit: "1 \<le> n mod 10" "n mod 10 < 10"
    using normalized by auto
  have tail: "five_fixed_reverse k (n div 10) < 10^k"
    by (rule five_fixed_reverse_bound)
  show ?thesis
    by (rule five_physical_first_width_after_zero_stripping
        [OF source positive reversed digit tail])
qed

ML \<open>
  val checked = @{thms five_decimal_count_between_powers
    five_scaled_leading_digit_width five_physical_first_width_after_zero_stripping
    five_physical_first_width_from_stripped_source};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Physical prefix width depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped physical prefix width proof" else ();
\<close>

end
