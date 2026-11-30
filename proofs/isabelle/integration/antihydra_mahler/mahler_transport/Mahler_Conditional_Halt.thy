theory Mahler_Conditional_Halt
  imports Mahler_Odd_Source_Scheduler_Refinement
begin

text \<open>Fractional safety and ledger safety are evaluated on the same centered
source. If the ledger stayed nonnegative, its attained minimum at odd ticks
would force every subsequent return to have length three. The resulting
positive integer affine orbit is incompatible with the exact dyadic
divisibility required by that neutral return.\<close>

lemma positive_coprime_ratio_cannot_persist:
  fixes s :: "nat \<Rightarrow> nat"
  assumes denominator: "1 < p" and coprime: "coprime p q"
    and positive: "0 < s 0" and step: "\<And>k. p * s (Suc k) = q * s k"
  shows False
proof -
  have scaled: "p^k * s k = q^k * s 0" for k
  proof (induction k)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    have "p^(Suc k) * s (Suc k) = p^k * (p * s (Suc k))"
      by (simp add: power_Suc mult_ac)
    also have "\<dots> = q * (p^k * s k)"
      using step[of k] by (simp add: mult_ac)
    also have "\<dots> = q^(Suc k) * s 0"
      by (simp add: Suc.IH power_Suc mult.assoc)
    finally show ?case .
  qed
  let ?k = "s 0"
  have "p^?k dvd q^?k * s 0" unfolding scaled[symmetric] by simp
  moreover have "coprime (p^?k) (q^?k)" using coprime by simp
  ultimately have "p^?k dvd s 0" by (simp add: coprime_dvd_mult_right_iff)
  then have "p^?k \<le> s 0" using positive by (rule dvd_imp_le)
  moreover have "s 0 < p^?k" by (rule power_gt_expt) (use denominator in simp)
  ultimately show False by simp
qed

locale mahler_z_safe_source =
  fixes D :: nat and t :: real
  assumes positive: "0 < D"
    and tail: "0 \<le> t" "t < 1/2"
    and all_safe: "z_candidate (of_nat D + t)"
begin

abbreviation state where "state n \<equiv> mahler_orbit D n"
abbreviation twice where "twice n \<equiv> 2 * fractional_endpoint D n t"
abbreviation gap where "gap n \<equiv> collatz_source_valuation (state n)"

lemma twice_bounds: "0 \<le> twice n" "twice n < 1"
proof -
  have "cylinder_guard D n t"
    unfolding cylinder_guard_def using tail candidate_prefix[OF all_safe, of n] by blast
  from guard_endpoint_bounds[OF this] show "0 \<le> twice n" "twice n < 1"
    by linarith+
qed

lemma twice_step:
  "twice (Suc n) = (3/2) * twice n - of_nat (state n mod 2)"
proof -
  have exact: "(2::real) * of_nat (state (Suc n)) =
      3 * of_nat (state n) + of_nat (state n mod 2)"
    using arg_cong[OF mahler_step_doubled[of "state n"], of "\<lambda>k. (of_nat k::real)"]
    by simp
  from exact show ?thesis
    unfolding fractional_endpoint_def by (simp add: power_Suc algebra_simps; linarith)
qed

lemma odd_twice_threshold: "odd (state n) \<longleftrightarrow> 2/3 \<le> twice n"
proof (cases "odd (state n)")
  case True
  then have "twice (Suc n) = (3/2) * twice n - 1"
    using twice_step[of n] by (simp add: odd_iff_mod_2_eq_one)
  with True twice_bounds(1)[of "Suc n"] show ?thesis by linarith
next
  case False
  then have "twice (Suc n) = (3/2) * twice n" using twice_step[of n] by simp
  with False twice_bounds(2)[of "Suc n"] show ?thesis by linarith
qed

lemma next_even:
  assumes "odd (state n)"
  shows "even (state (Suc n))"
proof -
  have "twice (Suc n) = (3/2) * twice n - 1"
    using assms twice_step[of n] by (simp add: odd_iff_mod_2_eq_one)
  with twice_bounds(2)[of n] have "twice (Suc n) < 2/3" by linarith
  then show ?thesis using odd_twice_threshold[of "Suc n"] by linarith
qed

lemma gap_two_forces_five_evens:
  assumes first: "odd (state n)" and second: "odd (state (n+2))" and k: "k < 5"
  shows "even (state (n+3+k))"
proof -
  have even_suc: "even (state (Suc n))" by (rule next_even[OF first])
  have second_suc: "odd (state (Suc (Suc n)))" using second by (simp add: numeral_eq_Suc)
  have a: "twice (Suc n) = (3/2) * twice n - 1"
    using first twice_step[of n] by (simp add: odd_iff_mod_2_eq_one)
  have b: "twice (Suc (Suc n)) = (3/2) * twice (Suc n)"
    using even_suc twice_step[of "Suc n"] by simp
  have c: "twice (Suc (Suc (Suc n))) = (3/2) * twice (Suc (Suc n)) - 1"
    using second_suc twice_step[of "Suc (Suc n)"] by (simp add: odd_iff_mod_2_eq_one)
  have bound: "twice (n+3) < 1/8"
    using a b c twice_bounds(2)[of n] by (simp add: numeral_eq_Suc; linarith)
  have bound_at: "twice (n+3+j) < (3/2)^j / 8" for j
  proof (induction j)
    case 0
    then show ?case using bound by simp
  next
    case (Suc j)
    have "twice (Suc (n+3+j)) \<le> (3/2) * twice (n+3+j)"
      using twice_step[of "n+3+j"] by simp
    with Suc.IH show ?case by (simp only: add_Suc_right power_Suc; linarith)
  qed
  have "k \<le> 4" using k by arith
  then have "(3/2::real)^k \<le> (3/2)^4" by (rule power_increasing) simp
  with bound_at[of k] odd_twice_threshold[of "n+3+k"] show ?thesis
    by (simp add: power_divide; linarith)
qed

lemma odd_return:
  assumes odd: "odd (state n)"
  shows "2 \<le> gap n" and "odd (state (n+gap n))"
    and "ledger_at D (n+gap n) = ledger_at D n + 3 - int (gap n)"
proof -
  from mahler_source_selected_odd_block[OF odd] have
    positive_gap: "0 < gap n" and endpoint: "odd (mahler_orbit (state n) (gap n))"
    and delta: "ledger_at (state n) (gap n) = 3 - int (gap n)"
    by blast+
  show at_next: "odd (state (n+gap n))" unfolding mahler_orbit_add by (rule endpoint)
  show "2 \<le> gap n"
  proof (rule ccontr)
    assume "\<not> 2 \<le> gap n"
    with positive_gap have "gap n = 1" by arith
    with at_next next_even[OF odd] show False by simp
  qed
  show "ledger_at D (n+gap n) = ledger_at D n + 3 - int (gap n)"
    using ledger_at_append[of D n "gap n"] delta by simp
qed

lemma short_return_forces_loss:
  assumes odd: "odd (state n)" and short: "gap n = 2"
  shows "6 \<le> gap (n+2)"
proof (rule ccontr)
  have next_odd: "odd (state (n+2))" using odd_return(2)[OF odd] short by simp
  let ?a = "gap (n+2)"
  assume "\<not> 6 \<le> ?a"
  with odd_return(1)[OF next_odd] have lt: "?a - 1 < 5" and span: "n+2+?a = n+3+(?a-1)"
    by arith+
  have "even (state (n+2+?a))" unfolding span
    by (rule gap_two_forces_five_evens[OF odd next_odd lt])
  with odd_return(2)[OF next_odd] show False by simp
qed

lemma has_odd: "\<exists>n. odd (state n)"
proof (rule ccontr)
  assume none: "\<not> (\<exists>n. odd (state n))"
  have step: "2 * state (Suc n) = 3 * state n" for n
    using none mahler_step_doubled[of "state n"] by simp
  show False
    using positive_coprime_ratio_cannot_persist[where p=2 and q=3 and s="\<lambda>n. state n"]
      positive step by (simp add: coprime_iff_gcd_eq_1 gcd_non_0_nat)
qed

lemma neutral_return:
  assumes "odd (state n)" and neutral: "gap n = 3"
  shows "8 * (19 * state (n+3) + 9) = 27 * (19 * state n + 9)"
proof -
  let ?u = "collatz_accelerated_target (state n)"
  have split: "3 * state n + 1 = 8 * ?u"
    using mahler_source_selected_odd_block(2)[OF assms(1)] neutral by simp
  have endpoint: "state (n+3) = 9 * ?u"
    using mahler_source_selected_odd_block(4)[OF assms(1)] neutral
    by (simp only: mahler_orbit_add; simp)
  have "8 * (19 * state (n+3) + 9) = 171 * (8 * ?u) + 72"
    by (simp add: endpoint algebra_simps)
  also have "\<dots> = 27 * (19 * state n + 9)"
    unfolding split[symmetric] by (simp add: algebra_simps)
  finally show ?thesis .
qed

theorem finite_negative:
  fixes initial :: int
  shows "\<exists>n. initial + ledger_at D n < 0"
proof (rule ccontr)
  let ?balance = "\<lambda>n. initial + ledger_at D n"
  let ?attained = "\<lambda>b::nat. \<exists>n. odd (state n) \<and> b = nat (?balance n)"
  let ?least = "LEAST b. ?attained b"
  assume no_failure: "\<not> (\<exists>n. ?balance n < 0)"
  have nonnegative: "0 \<le> ?balance n" for n
    using no_failure by (simp only: not_le[symmetric]) blast
  have "\<exists>b. ?attained b" using has_odd by blast
  then have "?attained ?least" using LeastI_ex[where P="?attained"] by blast
  then obtain start where start_odd: "odd (state start)"
    and start_value: "?least = nat (?balance start)" by blast
  have at_min: "?balance start = int ?least" using nonnegative[of start] start_value by simp
  have minimal: "int ?least \<le> ?balance n" if "odd (state n)" for n
  proof -
    have "?attained (nat (?balance n))" using that by blast
    then have "?least \<le> nat (?balance n)" by (rule Least_le)
    then show ?thesis using nonnegative[of n] by simp
  qed

  have locked:
    "gap n = 3 \<and> odd (state (n+3)) \<and> ?balance (n+3) = int ?least"
    if odd: "odd (state n)" and balance: "?balance n = int ?least" for n
  proof -
    have next_odd: "odd (state (n+gap n))" and next_balance:
      "?balance (n+gap n) = ?balance n + 3 - int (gap n)"
      using odd_return[OF odd] by simp_all
    have "gap n \<le> 3" using next_balance balance minimal[OF next_odd] by linarith
    moreover have "gap n \<noteq> 2"
    proof
      assume short: "gap n = 2"
      then have next_two: "odd (state (n+2))" and gain: "?balance (n+2) = int ?least + 1"
        using next_odd next_balance balance by simp_all
      let ?a = "gap (n+2)"
      have loss: "6 \<le> ?a" by (rule short_return_forces_loss[OF odd short])
      have after: "?balance (n+2+?a) = ?balance (n+2) + 3 - int ?a"
        using odd_return(3)[OF next_two] by simp
      from after gain loss minimal[OF odd_return(2)[OF next_two]] show False by linarith
    qed
    moreover have "2 \<le> gap n" by (rule odd_return(1)[OF odd])
    ultimately have "gap n = 3" by arith
    with next_balance next_odd balance show ?thesis by simp
  qed

  have anchors: "odd (state (start+3*k)) \<and> ?balance (start+3*k) = int ?least" for k
  proof (induction k)
    case 0
    then show ?case using start_odd at_min by simp
  next
    case (Suc k)
    from locked[OF Suc.IH[THEN conjunct1] Suc.IH[THEN conjunct2]]
    show ?case by (simp add: algebra_simps)
  qed
  let ?s = "\<lambda>k. 19 * state (start+3*k) + 9"
  have neutral: "8 * ?s (Suc k) = 27 * ?s k" for k
  proof -
    have o: "odd (state (start+3*k))" using anchors by blast
    have "gap (start+3*k) = 3" using locked[OF o anchors[of k, THEN conjunct2]] by blast
    from neutral_return[OF o this] show ?thesis by (simp add: algebra_simps)
  qed
  show False using positive_coprime_ratio_cannot_persist[where p=8 and q=27 and s="?s"] neutral
    by (simp add: coprime_iff_gcd_eq_1 gcd_non_0_nat)
qed
end

theorem mahler_z_safe_first_negative_ledger:
  fixes t :: real and initial :: int
  assumes "0 < D" "0 \<le> t" "t < 1/2" "z_candidate (of_nat D + t)"
  shows "\<exists>n. initial + ledger_at D n < 0 \<and> (\<forall>j<n. 0 \<le> initial + ledger_at D j)"
proof -
  let ?negative = "\<lambda>n. initial + ledger_at D n < 0"
  let ?first = "LEAST n. ?negative n"
  interpret source: mahler_z_safe_source D t by (unfold_locales; rule assms)
  have "?negative ?first" by (rule LeastI_ex[OF source.finite_negative])
  moreover have "0 \<le> initial + ledger_at D j" if "j < ?first" for j
    using not_less_Least[OF that] by simp
  ultimately show ?thesis by blast
qed

theorem antihydra_z_safe_join_arithmetic_failure:
  fixes y :: real and initial :: int
  assumes source: "0 < D" and live: "0 \<le> initial"
    and join: "floor y = int D" and safe: "z_candidate y"
  shows "\<And>k. floor (y*(3/2)^k) = int (antihydra_family_orbit (D+1) k - 1)"
    and "\<exists>n. 0 < n \<and> antihydra_family_balance (D+1) initial n < 0 \<and>
      (\<forall>j<n. 0 \<le> antihydra_family_balance (D+1) initial j)"
proof -
  have y: "y = of_nat D + frac y"
    using candidate_integer_part(1)[OF safe] join by simp
  have tail: "0 \<le> frac y" "frac y < 1/2"
    using candidate_integer_part[OF safe] by blast+
  have lo: "of_nat D \<le> y" and hi: "y < of_nat D + 1/2"
    using y tail by linarith+
  show "floor (y*(3/2)^k) = int (antihydra_family_orbit (D+1) k - 1)" for k
  proof -
    have bounds: "of_nat (mahler_orbit D k) \<le> y*(3/2)^k"
      "y*(3/2)^k < of_nat (mahler_orbit D k)+1/2"
      using safe_prefix_exact[OF lo hi, of k] candidate_prefix[OF safe, of k] by auto
    have upper: "y*(3/2)^k < of_nat (mahler_orbit D k)+1" using bounds(2) by linarith
    have "floor (y*(3/2)^k) = int (mahler_orbit D k)"
      by (rule floor_unique) (use bounds(1) upper in simp_all)
    then show ?thesis using antihydra_family_centered_orbit[of D k] by simp
  qed
  have z: "z_candidate (of_nat D + frac y)" using y safe by simp
  obtain n where negative: "initial + ledger_at D n < 0"
    and before: "\<forall>j<n. 0 \<le> initial + ledger_at D j"
    using mahler_z_safe_first_negative_ledger[OF source tail z, of initial] by blast
  have "0 < n" using live negative by (cases n) auto
  with negative before show "\<exists>n. 0 < n \<and> antihydra_family_balance (D+1) initial n < 0 \<and>
      (\<forall>j<n. 0 \<le> antihydra_family_balance (D+1) initial j)"
    unfolding antihydra_family_centered_balance by blast
qed

corollary antihydra_z_safe_later_join_first_failure:
  fixes y :: real
  assumes live: "antihydra_block_safe 8 0 m"
    and join: "floor y = int (antihydra_family_orbit 8 m - 1)"
    and safe: "z_candidate y"
  shows "\<exists>n>0. antihydra_family_balance 8 0 (m+n) < 0 \<and>
    (\<forall>j<m+n. 0 \<le> antihydra_family_balance 8 0 j)"
proof -
  let ?D = "mahler_orbit 7 m"
  let ?balance = "antihydra_family_balance 8 0"
  have positive: "0 < mahler_orbit 7 k" for k
  proof (induction k)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    show ?case unfolding mahler_orbit.simps(2) mahler_D_step_def
      using Suc.IH by presburger
  qed
  have at_join: "0 \<le> ?balance m" and past: "\<And>j. j \<le> m \<Longrightarrow> 0 \<le> ?balance j"
    using live unfolding antihydra_block_safe_iff_balances by auto
  have floor_join: "floor y = int ?D"
    using join by (simp add: antihydra_source_eight_centered_orbit)
  have suffix: "antihydra_family_balance (?D+1) (?balance m) j = ?balance (m+j)" for j
  proof -
    have source_balance: "?balance k = ledger_at 7 k" for k
      using antihydra_family_centered_balance[where D=7 and initial=0 and n=k] by simp
    show ?thesis
      by (simp only: antihydra_family_centered_balance source_balance ledger_at_append)
  qed
  obtain n where positive_n: "0 < n" and loss: "?balance (m+n) < 0"
    and prefix: "\<And>j. j<n \<Longrightarrow> 0 \<le> ?balance (m+j)"
    using antihydra_z_safe_join_arithmetic_failure(2)[OF positive[of m] at_join floor_join safe]
    unfolding suffix by blast
  have "0 \<le> ?balance j" if "j < m+n" for j
  proof (cases "j \<le> m")
    case True
    then show ?thesis by (rule past)
  next
    case False
    then have "j-m < n" using that by arith
    moreover have "m+(j-m) = j" using False by arith
    ultimately show ?thesis using prefix[of "j-m"] by simp
  qed
  with positive_n loss show ?thesis by blast
qed

theorem mahler_bounded_gap_two_control:
  "cylinder_guard 9 8 (53/108)"
  "collatz_source_valuation 9 = 2"
  "collatz_source_valuation (mahler_orbit 9 2) = 6"
  "1 + ledger_at 9 8 < 0"
  "\<forall>j<8. 0 \<le> 1 + ledger_at 9 j"
proof -
  have cases: "n \<le> (8::nat) \<longleftrightarrow>
    n=0 \<or> n=1 \<or> n=2 \<or> n=3 \<or> n=4 \<or> n=5 \<or> n=6 \<or> n=7 \<or> n=8" for n
    by arith
  have lo: "of_nat 9 \<le> (9::real)+53/108" and hi: "(9::real)+53/108 < of_nat 9+1/2"
    by simp_all
  have bounds: "of_nat (mahler_orbit 9 n) \<le> ((9::real)+53/108)*(3/2)^n
    \<and> ((9::real)+53/108)*(3/2)^n < of_nat (mahler_orbit 9 n)+1/2" if "n \<le> 8" for n
  proof -
    have "n=0 \<or> n=1 \<or> n=2 \<or> n=3 \<or> n=4 \<or> n=5 \<or> n=6 \<or> n=7 \<or> n=8"
      using cases[of n] that by blast
    then show ?thesis by (auto simp: mahler_D_step_def power_divide; linarith)
  qed
  have safe: "safe_prefix 8 ((9::real)+53/108)"
    by (rule safe_prefix_exact[OF lo hi, THEN iffD2]) (use bounds in simp)
  show "cylinder_guard 9 8 (53/108)"
    using safe by (simp add: cylinder_guard_def)
  show "collatz_source_valuation 9 = 2"
    by (simp add: collatz_source_valuation_def collatz_source_split_def strip_twos.simps)
  show "collatz_source_valuation (mahler_orbit 9 2) = 6"
    by (simp add: mahler_D_step_def collatz_source_valuation_def
        collatz_source_split_def strip_twos.simps)
  show "1 + ledger_at 9 8 < 0"
    by (simp add: ledger_at_numeral mahler_D_step_def)
  have before: "n < (8::nat) \<longleftrightarrow>
    n=0 \<or> n=1 \<or> n=2 \<or> n=3 \<or> n=4 \<or> n=5 \<or> n=6 \<or> n=7" for n
    by arith
  show "\<forall>j<8. 0 \<le> 1 + ledger_at 9 j"
    by (auto simp: before ledger_at_numeral mahler_D_step_def)
qed

ML \<open>
  val checked = @{thms mahler_z_safe_first_negative_ledger
    antihydra_z_safe_join_arithmetic_failure antihydra_z_safe_later_join_first_failure
    mahler_bounded_gap_two_control};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Mahler conditional halt theorem uses an untrusted proof";
\<close>

end
