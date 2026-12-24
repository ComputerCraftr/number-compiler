theory XOR_Reverse_Octal_Pi_Scaled
  imports XOR_Reverse_Octal_Pi_Witness.XOR_Reverse_Octal_Pi_Witness
begin

text \<open>The finite signed quotient arithmetic used by the pi source.
This proves an arithmetic contract, not an execution refinement of Python,
its resource accounting, or an independently issued real source.\<close>

definition atan_divisor :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "atan_divisor q i = (2*i+1) * q^(2*i+1)"

definition atan_ceiling :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "atan_ceiling scale divisor = scale div divisor + (if scale mod divisor = 0 then 0 else 1)"

definition atan_signed_lower :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "atan_signed_lower q scale n = (\<Sum>i<n. if even i then int (scale div atan_divisor q i)
    else - int (atan_ceiling scale (atan_divisor q i)))"

definition atan_signed_upper :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "atan_signed_upper q scale n = (\<Sum>i<n. if even i then int (atan_ceiling scale (atan_divisor q i))
    else - int (scale div atan_divisor q i))"

definition atan_scaled_partial :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "atan_scaled_partial q scale n = (\<Sum>i<n. if even i then real scale / real (atan_divisor q i)
    else - (real scale / real (atan_divisor q i)))"

lemma atan_quotient_bounds:
  assumes positive: "0 < divisor"
  shows "real (scale div divisor) \<le> real scale / real divisor"
    "real scale / real divisor \<le> real (atan_ceiling scale divisor)"
proof -
  show "real (scale div divisor) \<le> real scale / real divisor"
    by (rule of_nat_div_le_of_nat)
  have pos: "(0::real) < real divisor" using positive by simp
  have rem: "scale mod divisor < divisor" using positive by simp
  have decomp: "real scale / real divisor = real (scale div divisor) +
      real (scale mod divisor) / real divisor"
    by (rule of_nat_of_nat_div_aux)
  show "real scale / real divisor \<le> real (atan_ceiling scale divisor)"
  proof (cases "scale mod divisor = 0")
    case True then show ?thesis using decomp by (simp add: atan_ceiling_def)
  next
    case False
    have "real (scale mod divisor) / real divisor < 1"
      using rem pos by (simp add: divide_less_eq)
    then show ?thesis using False decomp by (simp add: atan_ceiling_def)
  qed
qed

lemma atan_signed_partial_bounds:
  assumes q: "0 < q"
  shows "of_int (atan_signed_lower q scale n) \<le> atan_scaled_partial q scale n"
    "atan_scaled_partial q scale n \<le> of_int (atan_signed_upper q scale n)"
proof -
  have both: "of_int (atan_signed_lower q scale n) \<le> atan_scaled_partial q scale n \<and>
      atan_scaled_partial q scale n \<le> of_int (atan_signed_upper q scale n)"
  proof (induction n)
    case 0
    then show ?case by (simp add: atan_signed_lower_def atan_signed_upper_def atan_scaled_partial_def)
  next
    case (Suc n)
    have positive: "0 < atan_divisor q n" using q by (simp add: atan_divisor_def)
    note bounds = atan_quotient_bounds[OF positive, of scale]
    show ?case using Suc.IH bounds
      by (cases "even n"; simp_all add: atan_signed_lower_def atan_signed_upper_def
        atan_scaled_partial_def sum.lessThan_Suc; linarith)
  qed
  show "of_int (atan_signed_lower q scale n) \<le> atan_scaled_partial q scale n"
    "atan_scaled_partial q scale n \<le> of_int (atan_signed_upper q scale n)"
    using both by blast+
qed

text \<open>The first exit is the failed while guard. The second is the
post-increment multiplication guard: when it fires the next power alone is
already greater than the scale, before multiplication by the next odd index.\<close>

lemma atan_failed_guard:
  fixes scale i pwr :: nat
  assumes "scale div (2*i+1) < pwr"
  shows "scale < pwr * (2*i+1)"
  using assms by (simp add: div_less_iff_less_mult)

lemma atan_power_guard:
  fixes scale q pwr i :: nat
  assumes q: "0 < q" and stop: "scale div (q*q) < pwr"
  shows "scale < (pwr*(q*q)) * (2*i+1)"
proof -
  have positive: "0 < q*q" using q by simp
  have first: "scale < pwr*(q*q)"
    using stop positive by (simp add: div_less_iff_less_mult)
  have grow: "pwr*(q*q) \<le> (pwr*(q*q)) * (2*i+1)"
    by (simp add: mult_le_cancel_left)
  show ?thesis using first grow by arith
qed

lemma atan_stopped_term_small:
  fixes scale divisor :: nat
  assumes "scale < divisor"
  shows "0 \<le> real scale / real divisor" "real scale / real divisor < 1"
proof -
  have pos: "(0::real) < real divisor" using assms by simp
  show "0 \<le> real scale / real divisor" by simp
  show "real scale / real divisor < 1" using assms pos
    by (simp add: divide_less_eq)
qed

lemma atan_scaled_term:
  assumes "0 < q"
  shows "real scale / real (atan_divisor q i) =
    real scale * (1 / real (2*i+1) * (1 / real q)^(2*i+1))"
  by (simp only: atan_divisor_def of_nat_mult of_nat_power divide_inverse
    mult_1_left inverse_mult_distrib power_inverse)

lemma atan_current_guard_exit:
  assumes "scale div (2*i+1) < q^(2*i+1)"
  shows "scale < atan_divisor q i"
  using atan_failed_guard[OF assms] by (simp add: atan_divisor_def mult.commute)

lemma atan_next_guard_exit:
  assumes q: "0 < q" and stop: "scale div (q*q) < q^(2*i+1)"
  shows "scale < atan_divisor q (Suc i)"
proof -
  have exponent: "2*Suc i+1 = (2*i+1)+2" by arith
  have next_power: "q^(2*Suc i+1) = q^(2*i+1) * (q*q)"
    by (simp add: exponent power_add power2_eq_square)
  show ?thesis using atan_power_guard[OF q stop, of "Suc i"]
    by (simp add: atan_divisor_def next_power mult.commute)
qed

lemma atan_signed_update_even:
  fixes lower upper partial tail_term observed scale :: real
  assumes "0 \<le> scale" "lower \<le> scale*partial" "scale*partial \<le> upper"
    "partial \<le> observed" "observed \<le> partial+tail_term" "scale*tail_term < 1"
  shows "lower \<le> scale*observed" "scale*observed \<le> upper+1"
proof -
  have low: "scale*partial \<le> scale*observed"
    by (rule mult_left_mono[OF assms(4) assms(1)])
  have high: "scale*observed \<le> scale*(partial+tail_term)"
    by (rule mult_left_mono[OF assms(5) assms(1)])
  have high': "scale*observed \<le> scale*partial + scale*tail_term"
    using high by (simp only: distrib_left)
  show "lower \<le> scale*observed" using assms(2) low by linarith
  show "scale*observed \<le> upper+1" using assms(3,6) high' by linarith
qed

lemma atan_signed_update_odd:
  fixes lower upper partial tail_term observed scale :: real
  assumes "0 \<le> scale" "lower \<le> scale*partial" "scale*partial \<le> upper"
    "partial-tail_term \<le> observed" "observed \<le> partial" "scale*tail_term < 1"
  shows "lower-1 \<le> scale*observed" "scale*observed \<le> upper"
proof -
  have low: "scale*(partial-tail_term) \<le> scale*observed"
    by (rule mult_left_mono[OF assms(4) assms(1)])
  have high: "scale*observed \<le> scale*partial"
    by (rule mult_left_mono[OF assms(5) assms(1)])
  have low': "scale*partial - scale*tail_term \<le> scale*observed"
    using low by (simp only: right_diff_distrib)
  show "lower-1 \<le> scale*observed" using assms(2,6) low' by linarith
  show "scale*observed \<le> upper" using high assms(3) by linarith
qed

definition atan_exact_partial :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "atan_exact_partial q n = (\<Sum>i<n. (-1)^i *
    (1 / real (2*i+1) * (1 / real q)^(2*i+1)))"

lemma atan_scaled_partial_exact:
  assumes q: "0 < q"
  shows "atan_scaled_partial q scale n = real scale * atan_exact_partial q n"
proof -
  have tail_term: "real scale / real (atan_divisor q i) = real scale *
      (1 / real (2*i+1) * (1 / real q)^(2*i+1))" for i
    by (rule atan_scaled_term[OF q])
  show ?thesis unfolding atan_scaled_partial_def atan_exact_partial_def sum_distrib_left
    by (rule sum.cong[OF refl]) (simp add: tail_term minus_one_power_iff)
qed

lemma atan_exact_remainder_even:
  assumes q: "1 < q" and even: "even n"
  shows "atan_exact_partial q n \<le> arctan (1 / real q)"
    "arctan (1 / real q) \<le> atan_exact_partial q n +
      (1 / real (2*n+1) * (1 / real q)^(2*n+1))"
proof -
  obtain h where n: "n = 2*h" using even by (rule evenE)
  have positive: "(0::real) < 1 / real q" and upper: "(1::real) / real q \<le> 1"
    using q by (simp_all add: divide_le_eq)
  note bounds = octal_pi_arctan_bounds[OF positive upper, of h]
  show "atan_exact_partial q n \<le> arctan (1 / real q)"
    using bounds(1) by (simp add: atan_exact_partial_def n mult.commute)
  show "arctan (1 / real q) \<le> atan_exact_partial q n +
      (1 / real (2*n+1) * (1 / real q)^(2*n+1))"
    using bounds(2) even by (simp add: atan_exact_partial_def n sum.lessThan_Suc mult.commute)
qed

lemma atan_exact_remainder_odd:
  assumes q: "1 < q" and odd: "odd n"
  shows "atan_exact_partial q n -
      (1 / real (2*n+1) * (1 / real q)^(2*n+1)) \<le> arctan (1 / real q)"
    "arctan (1 / real q) \<le> atan_exact_partial q n"
proof -
  obtain h where n: "n = 2*h+1" using odd by (rule oddE)
  have next_power: "2*Suc h = Suc n" using n by arith
  have positive: "(0::real) < 1 / real q" and upper: "(1::real) / real q \<le> 1"
    using q by (simp_all add: divide_le_eq)
  note lower = octal_pi_arctan_bounds(1)[OF positive upper, of "Suc h"]
  note upper_bound = octal_pi_arctan_bounds(2)[OF positive upper, of h]
  have lower': "(\<Sum>k<Suc n. (-1)^k *
      (1 / real (k*2+1) * (1 / real q)^(k*2+1))) \<le> arctan (1 / real q)"
    using lower by (simp only: next_power)
  have split: "(\<Sum>k<Suc n. (-1)^k *
      (1 / real (k*2+1) * (1 / real q)^(k*2+1))) =
      atan_exact_partial q n - (1 / real (2*n+1) * (1 / real q)^(2*n+1))"
    using odd by (simp add: atan_exact_partial_def sum.lessThan_Suc mult.commute)
  show "atan_exact_partial q n -
      (1 / real (2*n+1) * (1 / real q)^(2*n+1)) \<le> arctan (1 / real q)"
    using lower' split by simp
  show "arctan (1 / real q) \<le> atan_exact_partial q n"
    using upper_bound by (simp add: atan_exact_partial_def n mult.commute)
qed

theorem atan_scaled_enclosure:
  assumes q: "1 < q" and stop: "scale < atan_divisor q n"
  shows "of_int (atan_signed_lower q scale n) - (if odd n then 1 else 0) \<le>
      real scale * arctan (1 / real q)"
    "real scale * arctan (1 / real q) \<le>
      of_int (atan_signed_upper q scale n) + (if even n then 1 else 0)"
proof -
  have qpos: "0 < q" using q by arith
  note partial = atan_signed_partial_bounds[OF qpos, of scale n]
  note exact = atan_scaled_partial_exact[OF qpos, of scale n]
  have tail_term: "real scale * (1 / real (2*n+1) * (1 / real q)^(2*n+1)) < 1"
    using atan_stopped_term_small(2)[OF stop] atan_scaled_term[OF qpos, of scale n] by simp
  have nonneg: "(0::real) \<le> real scale" by simp
  have both: "of_int (atan_signed_lower q scale n) - (if odd n then 1 else 0) \<le>
      real scale * arctan (1 / real q) \<and>
    real scale * arctan (1 / real q) \<le>
      of_int (atan_signed_upper q scale n) + (if even n then 1 else 0)"
  proof (cases "even n")
    case True
    note remainder = atan_exact_remainder_even[OF q True]
    note result = atan_signed_update_even[OF nonneg _ _ remainder tail_term]
    show ?thesis using result partial exact True by simp
  next
    case False
    then have odd: "odd n" by simp
    note remainder = atan_exact_remainder_odd[OF q odd]
    note result = atan_signed_update_odd[OF nonneg _ _ remainder tail_term]
    show ?thesis using result partial exact False by simp
  qed
  show "of_int (atan_signed_lower q scale n) - (if odd n then 1 else 0) \<le>
      real scale * arctan (1 / real q)"
    "real scale * arctan (1 / real q) \<le>
      of_int (atan_signed_upper q scale n) + (if even n then 1 else 0)"
    using both by blast+
qed

definition atan_integer_lower :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "atan_integer_lower q scale n = atan_signed_lower q scale n - (if odd n then 1 else 0)"

definition atan_integer_upper :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "atan_integer_upper q scale n = atan_signed_upper q scale n + (if even n then 1 else 0)"

theorem machin_scaled_enclosure:
  assumes stop5: "scale < atan_divisor 5 n5"
    and stop239: "scale < atan_divisor 239 n239"
  shows "of_int (16 * atan_integer_lower 5 scale n5 - 4 * atan_integer_upper 239 scale n239)
      \<le> real scale * pi"
    "real scale * pi \<le>
      of_int (16 * atan_integer_upper 5 scale n5 - 4 * atan_integer_lower 239 scale n239)"
proof -
  have five: "1 < (5::nat)" and other: "1 < (239::nat)" by simp_all
  note a = atan_scaled_enclosure[OF five stop5]
  note b = atan_scaled_enclosure[OF other stop239]
  have pi_id: "pi = 16 * arctan (1/5) - 4 * arctan (1/239)"
    using machin by linarith
  have ident: "real scale * pi = 16 * (real scale * arctan (1/5)) -
      4 * (real scale * arctan (1/239))"
    by (simp add: pi_id algebra_simps)
  have a_lower: "of_int (atan_integer_lower 5 scale n5) \<le>
      real scale * arctan (1 / (5::real))"
    using a(1) by (cases "even n5") (simp_all add: atan_integer_lower_def)
  have a_upper: "real scale * arctan (1 / (5::real)) \<le>
      of_int (atan_integer_upper 5 scale n5)"
    using a(2) by (cases "even n5") (simp_all add: atan_integer_upper_def)
  have b_lower: "of_int (atan_integer_lower 239 scale n239) \<le>
      real scale * arctan (1 / (239::real))"
    using b(1) by (cases "even n239") (simp_all add: atan_integer_lower_def)
  have b_upper: "real scale * arctan (1 / (239::real)) \<le>
      of_int (atan_integer_upper 239 scale n239)"
    using b(2) by (cases "even n239") (simp_all add: atan_integer_upper_def)
  show "of_int (16 * atan_integer_lower 5 scale n5 - 4 * atan_integer_upper 239 scale n239)
      \<le> real scale * pi"
    using a_lower b_upper unfolding ident
    by (simp only: of_int_diff of_int_mult of_int_numeral; linarith)
  show "real scale * pi \<le>
      of_int (16 * atan_integer_upper 5 scale n5 - 4 * atan_integer_lower 239 scale n239)"
    using a_upper b_lower unfolding ident
    by (simp only: of_int_diff of_int_mult of_int_numeral; linarith)
qed

lemma atan_rounding_control:
  "atan_ceiling 8 3 = 3" "atan_ceiling 9 3 = 3"
  "atan_signed_lower 5 256 1 = 51" "atan_signed_upper 5 256 1 = 52"
  by (simp_all add: atan_ceiling_def atan_signed_lower_def atan_signed_upper_def
    atan_divisor_def sum.lessThan_Suc)

ML \<open>
 val checked = @{thms atan_quotient_bounds atan_signed_partial_bounds atan_failed_guard
   atan_power_guard atan_stopped_term_small atan_scaled_term atan_current_guard_exit
   atan_next_guard_exit atan_signed_update_even atan_signed_update_odd
   atan_scaled_partial_exact atan_exact_remainder_even atan_exact_remainder_odd
   atan_scaled_enclosure machin_scaled_enclosure atan_rounding_control};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted scaled arctangent arithmetic";
\<close>

end
