theory Shared_Machin_Radix_Readout
  imports Shared_Real_Source.Shared_Machin_Floor
begin

text \<open>A finite most-significant-first digit word is accepted only after
its length, every digit and the quotient-plus-Horner decomposition have been
checked against the certified Machin floor. This is an arithmetic source
contract, not a claim about an executable issuer or its resource bounds.\<close>

lemma radix_horner_foldl:
  fixes radix :: nat
  shows "foldl (\<lambda>value digit. radix*value+digit) 0 word =
    horner_sum id radix (rev word)"
  unfolding horner_sum_foldr by (simp add: foldl_conv_foldr add.commute)

lemma radix_enclosure_floor:
  fixes x lo hi :: real and radix :: nat
  assumes radix: "0 < radix" and lower: "lo \<le> x" and upper: "x < hi"
    and cell_lower: "real r \<le> (real radix)^k * lo"
    and cell_upper: "(real radix)^k * hi \<le> real (Suc r)"
  shows "floor ((real radix)^k * x) = int r"
proof (rule floor_unique)
  have scale: "0 < (real radix)^k" using radix by simp
  have low: "(real radix)^k * lo \<le> (real radix)^k * x"
    using lower by (rule mult_left_mono) simp
  have high: "(real radix)^k * x < (real radix)^k * hi"
    using upper scale by (rule mult_strict_left_mono)
  show "of_int (int r) \<le> (real radix)^k * x" using order_trans[OF cell_lower low] by simp
  show "(real radix)^k * x < of_int (int r) + 1" using less_le_trans[OF high cell_upper] by simp
qed

lemma radix_horner_digits_bound:
  fixes radix :: nat
  assumes valid: "\<forall>d\<in>set word. d < radix"
  shows "horner_sum id radix word < radix ^ length word"
  using valid
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons d word)
  have digit: "d < radix" and tail: "\<forall>x\<in>set word. x < radix"
    using Cons.prems by auto
  have tail_bound: "horner_sum id radix word < radix ^ length word"
    by (rule Cons.IH[OF tail])
  have upper: "radix * Suc (horner_sum id radix word) \<le> radix * radix ^ length word"
    by (rule mult_le_mono2) (use tail_bound in simp)
  have lower: "d + radix * horner_sum id radix word < radix * Suc (horner_sum id radix word)"
    using digit by (simp only: mult_Suc_right; arith)
  have "d + radix * horner_sum id radix word < radix * radix ^ length word"
    by (rule less_le_trans[OF lower upper])
  then show ?case by (simp add: id_def power_Suc)
qed

theorem machin_radix_checked_horner_readout:
  fixes radix digits extra offset n5 n239 scale divisor width :: nat
    and lower upper quotient :: int and word :: "nat list"
  assumes scale_eq: "scale = radix^(digits+extra)"
    and divisor_eq: "divisor = radix^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and radix: "1 < radix"
    and stop5: "scale < atan_divisor 5 n5"
    and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and width: "length word = width"
    and valid: "\<forall>d\<in>set word. d < radix"
    and checked: "lower div int divisor = quotient * int (radix^width) +
      int (horner_sum id radix (rev word))"
  shows "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    and "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) =
      quotient"
    and "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    and "int (horner_sum id radix (rev word)) < int (radix^width)"
    and "length word = width \<and> (\<forall>d\<in>set word. d < radix)"
proof -
  have exact: "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    by (rule machin_radix_equal_quotient_floor[OF scale_eq divisor_eq lower_eq upper_eq
      radix stop5 stop239 equal])
  have valid_rev: "\<forall>d\<in>set (rev word). d < radix" using valid by simp
  have bound_nat: "horner_sum id radix (rev word) < radix^width"
    using radix_horner_digits_bound[OF valid_rev] width by simp
  have bound: "int (horner_sum id radix (rev word)) < int (radix^width)"
    using bound_nat by simp
  have nonnegative: "0 \<le> int (horner_sum id radix (rev word))" by simp
  have nonzero: "int (radix^width) \<noteq> 0" using radix by simp
  have part_div: "int (horner_sum id radix (rev word)) div int (radix^width) = 0"
    by (rule div_pos_pos_trivial[OF nonnegative bound])
  have part_mod: "int (horner_sum id radix (rev word)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    by (rule mod_pos_pos_trivial[OF nonnegative bound])
  show "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor" by (rule exact)
  show "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) = quotient"
    using exact checked nonzero part_div by simp
  show "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    using exact checked part_mod by simp
  show "int (horner_sum id radix (rev word)) < int (radix^width)" by (rule bound)
  show "length word = width \<and> (\<forall>d\<in>set word. d < radix)" using width valid by blast
qed

text \<open>The source loop may accumulate signed floor quotients once and
count the nonzero remainders on their respective alternating sides. These
are mathematical integer sums, not a proof of execution, charge accounting,
or of either stopping guard.\<close>

definition atan_floor_signed_sum :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "atan_floor_signed_sum q scale n = (\<Sum>i<n.
    if even i then int (scale div atan_divisor q i) else - int (scale div atan_divisor q i))"

definition atan_negative_round_count :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "atan_negative_round_count q scale n = (\<Sum>i<n.
    if odd i \<and> scale mod atan_divisor q i \<noteq> 0 then 1 else 0)"

definition atan_positive_round_count :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "atan_positive_round_count q scale n = (\<Sum>i<n.
    if even i \<and> scale mod atan_divisor q i \<noteq> 0 then 1 else 0)"

lemma atan_floor_count_step:
  "atan_floor_signed_sum q scale (Suc n) = atan_floor_signed_sum q scale n +
    (if even n then int (scale div atan_divisor q n) else - int (scale div atan_divisor q n))"
  "atan_negative_round_count q scale (Suc n) = atan_negative_round_count q scale n +
    (if odd n \<and> scale mod atan_divisor q n \<noteq> 0 then 1 else 0)"
  "atan_positive_round_count q scale (Suc n) = atan_positive_round_count q scale n +
    (if even n \<and> scale mod atan_divisor q n \<noteq> 0 then 1 else 0)"
  by (simp_all add: atan_floor_signed_sum_def atan_negative_round_count_def
    atan_positive_round_count_def sum.lessThan_Suc)

lemma atan_signed_floor_count_identity:
  "atan_signed_lower q scale n = atan_floor_signed_sum q scale n - int (atan_negative_round_count q scale n)"
  "atan_signed_upper q scale n = atan_floor_signed_sum q scale n + int (atan_positive_round_count q scale n)"
proof -
  have both: "atan_signed_lower q scale n = atan_floor_signed_sum q scale n - int (atan_negative_round_count q scale n) \<and>
      atan_signed_upper q scale n = atan_floor_signed_sum q scale n + int (atan_positive_round_count q scale n)"
  proof (induction n)
    case 0
    then show ?case by (simp add: atan_signed_lower_def atan_signed_upper_def
      atan_floor_signed_sum_def atan_negative_round_count_def atan_positive_round_count_def)
  next
    case (Suc n)
    show ?case using Suc.IH
      by (cases "even n"; cases "scale mod atan_divisor q n = 0";
        simp_all add: atan_signed_lower_def atan_signed_upper_def atan_floor_signed_sum_def
          atan_negative_round_count_def atan_positive_round_count_def atan_ceiling_def
          sum.lessThan_Suc; linarith)
  qed
  show "atan_signed_lower q scale n = atan_floor_signed_sum q scale n - int (atan_negative_round_count q scale n)"
    "atan_signed_upper q scale n = atan_floor_signed_sum q scale n + int (atan_positive_round_count q scale n)"
    using both by blast+
qed

theorem atan_floor_count_enclosure:
  assumes q: "1 < q" and stop: "scale < atan_divisor q n"
  shows "of_int (atan_floor_signed_sum q scale n - int (atan_negative_round_count q scale n) -
      (if odd n then 1 else 0)) \<le> real scale * arctan (1 / real q)"
    "real scale * arctan (1 / real q) \<le>
      of_int (atan_floor_signed_sum q scale n + int (atan_positive_round_count q scale n) +
        (if even n then 1 else 0))"
  using atan_scaled_enclosure[OF q stop] atan_signed_floor_count_identity[where q=q and scale=scale and n=n]
  by (simp_all add: of_int_diff of_int_add split: if_splits)

text \<open>The native Machin implementation divides the retained quotient by
the current odd factor and carries a sticky bit for earlier nonzero
remainders. It then advances the power by two factors of q. The following
natural-number facts describe that arithmetic; the bounded limb operations,
the captured C++ control flow and resource accounting remain separate.\<close>

lemma atan_nested_quotient_and_sticky:
  fixes scale power factor :: nat
  assumes power: "0 < power"
  shows "(scale div power) div factor = scale div (power*factor)"
    "(scale mod (power*factor) \<noteq> 0) \<longleftrightarrow>
      (scale mod power \<noteq> 0 \<or> (scale div power) mod factor \<noteq> 0)"
    "atan_ceiling scale (power*factor) = (scale div power) div factor +
      (if scale mod power \<noteq> 0 \<or> (scale div power) mod factor \<noteq> 0 then 1 else 0)"
proof -
  have nonzero: "power \<noteq> 0" using power by simp
  show "(scale div power) div factor = scale div (power*factor)"
    by (simp only: div_mult2_eq)
  show rem: "(scale mod (power*factor) \<noteq> 0) \<longleftrightarrow>
      (scale mod power \<noteq> 0 \<or> (scale div power) mod factor \<noteq> 0)"
    by (simp add: mod_mult2_eq nonzero disj_assoc disj_commute disj_left_commute)
  show "atan_ceiling scale (power*factor) = (scale div power) div factor +
      (if scale mod power \<noteq> 0 \<or> (scale div power) mod factor \<noteq> 0 then 1 else 0)"
    using rem by (auto simp: atan_ceiling_def div_mult2_eq split: if_splits)
qed

lemma atan_two_division_sticky:
  fixes scale power q :: nat
  assumes power: "0 < power" and q: "0 < q"
  shows "((scale div power) div q) div q = scale div (power*(q*q))"
    "(scale mod (power*(q*q)) \<noteq> 0) \<longleftrightarrow>
      (scale mod power \<noteq> 0 \<or> (scale div power) mod q \<noteq> 0 \<or>
       ((scale div power) div q) mod q \<noteq> 0)"
proof -
  have p: "power \<noteq> 0" and nonzero: "q \<noteq> 0" using power q by simp_all
  show "((scale div power) div q) div q = scale div (power*(q*q))"
    by (simp only: div_mult2_eq)
  show "(scale mod (power*(q*q)) \<noteq> 0) \<longleftrightarrow>
      (scale mod power \<noteq> 0 \<or> (scale div power) mod q \<noteq> 0 \<or>
       ((scale div power) div q) mod q \<noteq> 0)"
    by (simp add: mod_mult2_eq p nonzero disj_assoc disj_commute disj_left_commute)
qed

lemma atan_native_current_zero_guard:
  fixes q scale n power :: nat
  assumes q: "0 < q" and power: "power = q^(2*n+1)"
    and zero: "(scale div power) div (2*n+1) = 0"
  shows "scale < atan_divisor q n"
proof (rule atan_current_guard_exit)
  have pos: "0 < power" using q power by simp
  have small: "scale div (power*(2*n+1)) = 0" using zero by (simp only: div_mult2_eq)
  show "scale div (2*n+1) < q^(2*n+1)"
    using small pos by (simp add: div_eq_0_iff div_less_iff_less_mult power mult.commute)
qed

lemma atan_native_next_zero_guard:
  fixes q scale n power :: nat
  assumes q: "0 < q" and power: "power = q^(2*n+1)"
    and zero: "((scale div power) div q) div q = 0"
  shows "scale < atan_divisor q (Suc n)"
proof (rule atan_next_guard_exit[OF q])
  have pos: "0 < power" using q power by simp
  have small: "scale div (power*(q*q)) = 0" using zero by (simp only: div_mult2_eq)
  show "scale div (q*q) < q^(2*n+1)"
    using small pos q by (simp add: div_eq_0_iff div_less_iff_less_mult power mult.commute)
qed

text \<open>The normalized reversal of the first n source digits.  This is a
finite arithmetic statement; it does not assert a runtime source binding.\<close>

definition radix_reversed_prefix :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> real" where
  "radix_reversed_prefix b digit n =
    horner_sum (\<lambda>i. real (digit i)) (real b) [0..<n] / real b ^ n"

lemma radix_reversed_prefix_step:
  assumes "0 < b"
  shows "real b * radix_reversed_prefix b digit (Suc n) -
    radix_reversed_prefix b digit n = real (digit n)"
proof -
  have nz: "(real b) \<noteq> 0" using assms by simp
  have power_nz: "(real b)^n \<noteq> 0" using nz by simp
  let ?H = "horner_sum (\<lambda>i. real (digit i)) (real b) [0..<n]"
  let ?P = "(real b)^n"
  have expanded: "radix_reversed_prefix b digit (Suc n) =
      (?H + ?P * real (digit n)) / (?P * real b)"
    unfolding radix_reversed_prefix_def
    by (simp add: upt_Suc_append horner_sum_append horner_sum_simps power_Suc mult.commute)
  have cancel_radix: "real b * ((?H + ?P * real (digit n)) / (?P * real b)) =
      (?H + ?P * real (digit n)) / ?P"
    using nz by (simp add: divide_inverse mult_ac)
  have split: "(?H + ?P * real (digit n)) / ?P = ?H / ?P + real (digit n)"
    using power_nz by (simp add: add_divide_distrib)
  have product: "real b * radix_reversed_prefix b digit (Suc n) =
      real b * ((?H + ?P * real (digit n)) / (?P * real b))"
    by (rule arg_cong[OF expanded])
  have completed: "real b * radix_reversed_prefix b digit (Suc n) =
      ?H / ?P + real (digit n)"
    by (rule trans[OF product trans[OF cancel_radix split]])
  show ?thesis
    apply (subst completed)
    by (simp only: radix_reversed_prefix_def add_diff_cancel_left')
qed

lemma radix_reversed_prefix_limit_digits_eventually_constant:
  fixes limit :: real
  assumes radix: "0 < b"
    and limit: "(radix_reversed_prefix b digit \<longlongrightarrow> limit) sequentially"
  shows "\<exists>N d. \<forall>n\<ge>N. digit n = d"
proof -
  have shifted: "((\<lambda>n. radix_reversed_prefix b digit (Suc n)) \<longlongrightarrow> limit) sequentially"
    by (rule LIMSEQ_Suc[OF limit])
  have digit_limit: "((\<lambda>n. real (digit n)) \<longlongrightarrow> real b * limit - limit) sequentially"
  proof -
    have eq: "(\<lambda>n. real (digit n)) =
      (\<lambda>n. real b * radix_reversed_prefix b digit (Suc n) - radix_reversed_prefix b digit n)"
      by (rule ext) (simp only: radix_reversed_prefix_step[OF radix])
    show ?thesis unfolding eq
      by (rule tendsto_diff[OF tendsto_mult_left[OF shifted] limit])
  qed
  obtain N where close: "\<And>n. N \<le> n \<Longrightarrow>
      norm (real (digit n) - (real b * limit - limit)) < 1/2"
    using LIMSEQ_D[OF digit_limit, of "1/2"] by auto
  have same: "digit n = digit N" if "N \<le> n" for n
  proof -
    have a: "\<bar>real (digit n) - (real b * limit - limit)\<bar> < 1/2"
      using close[OF that] by simp
    have z: "\<bar>real (digit N) - (real b * limit - limit)\<bar> < 1/2"
      using close[of N] by simp
    show ?thesis
    proof (cases "digit n < digit N")
      case True
      then have "Suc (digit n) \<le> digit N" by simp
      then have "real (digit n) + 1 \<le> real (digit N)" by simp
      with a z show ?thesis by (auto simp: abs_less_iff; linarith)
    next
      case False
      show ?thesis
      proof (cases "digit N < digit n")
        case True
        then have "Suc (digit N) \<le> digit n" by simp
        then have "real (digit N) + 1 \<le> real (digit n)" by simp
        with a z show ?thesis by (auto simp: abs_less_iff; linarith)
      next
        case False
        with \<open>\<not> digit n < digit N\<close> show ?thesis by simp
      qed
    qed
  qed
  show ?thesis by (intro exI[of _ N] exI[of _ "digit N"] allI impI) (rule same)
qed

text \<open>Canonical base-b fractional digits are obtained from the actual
fractional-part orbit, including leading zeroes.  An eventually constant
tail is a geometric rational tail, independent of a choice of period.\<close>

definition radix_fractional_tail :: "nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "radix_fractional_tail b x n = frac (real b ^ n * x)"

definition radix_fractional_digit :: "nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> nat" where
  "radix_fractional_digit b x n = nat (floor (real b * radix_fractional_tail b x n))"

lemma radix_fractional_tail_bounds:
  "0 \<le> radix_fractional_tail b x n" "radix_fractional_tail b x n < 1"
  unfolding radix_fractional_tail_def by (simp_all add: frac_lt_1)

lemma radix_fractional_digit_floor:
  "real (radix_fractional_digit b x n) =
    of_int (floor (real b * radix_fractional_tail b x n))"
proof -
  have nonnegative: "0 \<le> floor (real b * radix_fractional_tail b x n)"
    by (simp add: le_floor_iff radix_fractional_tail_bounds)
  show ?thesis unfolding radix_fractional_digit_def by (rule of_nat_nat[OF nonnegative])
qed

lemma radix_fractional_tail_step:
  "radix_fractional_tail b x (Suc n) =
    real b * radix_fractional_tail b x n - real (radix_fractional_digit b x n)"
proof -
  have fractional: "frac (real b ^ Suc n * x) = frac (real b * radix_fractional_tail b x n)"
  proof -
    have eq: "real b * radix_fractional_tail b x n =
        real b ^ Suc n * x - of_int (int b * floor (real b ^ n * x))"
      by (simp add: radix_fractional_tail_def frac_def algebra_simps)
    show ?thesis by (simp only: eq frac_def floor_diff_of_int; simp)
  qed
  show ?thesis unfolding radix_fractional_tail_def[of b x "Suc n"] fractional
    by (simp only: frac_def radix_fractional_digit_floor)
qed

lemma radix_fractional_constant_tail_rational:
  assumes radix: "2 \<le> b"
    and tail_repeats: "\<And>i. N \<le> i \<Longrightarrow>
      radix_fractional_digit b x (Suc i) = radix_fractional_digit b x i"
  shows "x \<in> \<rat>"
proof -
  let ?gap = "radix_fractional_tail b x (Suc N) - radix_fractional_tail b x N"
  have scale: "radix_fractional_tail b x (N+k+1) - radix_fractional_tail b x (N+k) =
      (real b)^k * ?gap" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have digit: "radix_fractional_digit b x (Suc (N+k)) = radix_fractional_digit b x (N+k)"
      by (rule tail_repeats) simp
    have scaled: "real b * (radix_fractional_tail b x (N+k+1) - radix_fractional_tail b x (N+k)) =
        real b * ((real b)^k * ?gap)"
      by (rule arg_cong[OF Suc.IH])
    have first_step: "radix_fractional_tail b x (N+Suc k+1) =
        real b * radix_fractional_tail b x (N+k+1) -
          real (radix_fractional_digit b x (Suc (N+k)))"
      using radix_fractional_tail_step[of b x "Suc (N+k)"] by simp
    have second_step: "radix_fractional_tail b x (N+Suc k) =
        real b * radix_fractional_tail b x (N+k) - real (radix_fractional_digit b x (N+k))"
      using radix_fractional_tail_step[of b x "N+k"] by simp
    have gap_step: "radix_fractional_tail b x (N+Suc k+1) -
        radix_fractional_tail b x (N+Suc k) =
        real b * (radix_fractional_tail b x (N+k+1) - radix_fractional_tail b x (N+k))"
      by (simp only: first_step second_step digit right_diff_distrib; simp add: algebra_simps)
    show ?case using trans[OF gap_step scaled] by (simp only: power_Suc mult_ac)
  qed
  have zero: "abs ?gap = 0"
  proof (rule real_archimedian_rdiv_eq_0[where c=1])
    show "0 \<le> abs ?gap" by simp
    fix m :: nat assume "0 < m"
    have small: "m \<le> b^m" by (rule less_imp_le, rule power_gt_expt) (use radix in simp)
    have growth: "real m \<le> (real b)^m" using small by simp
    have "real m * abs ?gap \<le> (real b)^m * abs ?gap"
      by (rule mult_right_mono[OF growth]) simp
    also have "... = abs (radix_fractional_tail b x (N+m+1) - radix_fractional_tail b x (N+m))"
      by (simp only: scale abs_mult; simp)
    also have "... \<le> 1"
      using radix_fractional_tail_bounds[of b x "N+m+1"]
        radix_fractional_tail_bounds[of b x "N+m"] by linarith
    finally show "real m * abs ?gap \<le> 1" .
  qed
  have equal: "radix_fractional_tail b x (Suc N) = radix_fractional_tail b x N"
    using zero by simp
  have diff: "((real b)^(Suc N)-(real b)^N)*x =
      of_int (floor ((real b)^(Suc N)*x) - floor ((real b)^N*x))"
    using equal unfolding radix_fractional_tail_def frac_def
    by (simp add: algebra_simps; linarith)
  have larger: "(real b)^N < (real b)^(Suc N)"
    by (rule power_strict_increasing) (use radix in simp_all)
  have nonzero: "(real b)^(Suc N)-(real b)^N \<noteq> 0" using larger by linarith
  have product: "x * ((real b)^(Suc N)-(real b)^N) =
      of_int (floor ((real b)^(Suc N)*x) - floor ((real b)^N*x))"
    using diff by (simp only: mult.commute)
  have quotient: "x = of_int (floor ((real b)^(Suc N)*x) - floor ((real b)^N*x)) /
      ((real b)^(Suc N)-(real b)^N)"
    by (rule iffD2[OF nonzero_eq_divide_eq[OF nonzero]], rule product)
  show ?thesis by (subst quotient) simp
qed

corollary radix_irrational_reversed_prefix_nonconvergent:
  assumes radix: "2 \<le> b" and irrational: "x \<notin> \<rat>"
  shows "\<not> (\<exists>L. (radix_reversed_prefix b (radix_fractional_digit b x) \<longlongrightarrow> L) sequentially)"
proof
  assume "\<exists>L. (radix_reversed_prefix b (radix_fractional_digit b x) \<longlongrightarrow> L) sequentially"
  then obtain L where limit: "(radix_reversed_prefix b (radix_fractional_digit b x) \<longlongrightarrow> L) sequentially" by blast
  obtain N d where digits: "\<forall>n\<ge>N. radix_fractional_digit b x n = d"
    using radix_reversed_prefix_limit_digits_eventually_constant[OF _ limit] radix by auto
  have tail_repeats: "radix_fractional_digit b x (Suc i) = radix_fractional_digit b x i" if "N \<le> i" for i
    using digits that by simp
  have "x \<in> \<rat>" by (rule radix_fractional_constant_tail_rational[OF radix tail_repeats])
  with irrational show False by contradiction
qed

text \<open>The multiplication input below is a least-significant-first
radix integer. The marker width and the emitted fractional prefix are
explicit source facts; no limit of an infinite reversed word is assumed.\<close>

lemma radix_lsf_product_residue:
  fixes m a b k :: nat
  shows "(m * (a mod b^k)) mod b^k = (m*a) mod b^k"
  by (rule mod_mult_right_eq)

lemma radix_horner_real_cast:
  "horner_sum real (real b) digits = real (horner_sum id b digits)"
  by (induction digits) (simp_all add: horner_sum_simps)

lemma radix_horner_digit_map:
  "horner_sum (\<lambda>i. real (digit i)) (real b) indices =
    horner_sum real (real b) (map digit indices)"
  by (induction indices) (simp_all add: horner_sum_simps)

lemma radix_fractional_prefix_decomposition:
  "(real b)^n * frac x =
    horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b) (rev [0..<n]) +
      radix_fractional_tail b x n"
proof (induction n)
  case 0
  then show ?case by (simp add: radix_fractional_tail_def)
next
  case (Suc n)
  have scaled: "real b * ((real b)^n * frac x) =
      real b * (horner_sum (\<lambda>i. real (radix_fractional_digit b x i))
        (real b) (rev [0..<n]) + radix_fractional_tail b x n)"
    by (rule arg_cong[OF Suc.IH])
  have word_step:
    "horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b) (rev [0..<Suc n]) =
      real (radix_fractional_digit b x n) +
        real b * horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b) (rev [0..<n])"
    by (simp add: upt_Suc_append horner_sum_simps)
  have right_step:
    "horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b) (rev [0..<Suc n]) +
        radix_fractional_tail b x (Suc n) =
      real b * (horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b) (rev [0..<n]) +
        radix_fractional_tail b x n)"
    by (simp only: word_step radix_fractional_tail_step; simp add: algebra_simps)
  have left_step: "(real b)^Suc n * frac x = real b * ((real b)^n * frac x)"
    by (simp only: power_Suc mult_ac)
  show ?case by (rule trans[OF left_step trans[OF scaled right_step[symmetric]]])
qed

theorem radix_lsf_two_tick_issued_interval:
  fixes b m a k z u w r :: nat and x observed :: real
  assumes radix: "2 \<le> b" and multiplier: "2 \<le> m" "m < b"
    and product: "u = (m*a) mod b^k" and nonzero: "u \<noteq> 0"
    and strip: "z \<le> k" "u = b^z * horner_sum id b digits"
      "length digits = k-z"
    and prefix: "map (radix_fractional_digit b x) [0..<k-z] = digits"
    and reversed: "r = horner_sum id b (rev digits)"
    and issued: "observed = real m * (real b)^w * frac x"
  shows "real m * (real b)^w * real r / (real b)^(k-z) \<le> observed"
    "observed \<le> real m * (real b)^w * (real r+1) / (real b)^(k-z)"
proof -
  have positive: "0 < (real b)^(k-z)" using radix by simp
  have nonnegative: "0 \<le> real m * (real b)^w" by simp
  have mapped: "map (radix_fractional_digit b x) (rev [0..<k-z]) = rev digits"
    using arg_cong[OF prefix, of rev] by (simp only: rev_map)
  have mapped_sum: "horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b)
      (rev [0..<k-z]) = horner_sum real (real b)
        (map (radix_fractional_digit b x) (rev [0..<k-z]))"
    by (rule radix_horner_digit_map)
  have selected_sum: "horner_sum real (real b)
      (map (radix_fractional_digit b x) (rev [0..<k-z])) =
        horner_sum real (real b) (rev digits)"
    by (rule arg_cong[OF mapped])
  have cast_sum: "horner_sum real (real b) (rev digits) =
      real (horner_sum id b (rev digits))"
    by (rule radix_horner_real_cast)
  have selected_value: "real (horner_sum id b (rev digits)) = real r"
    by (rule arg_cong[OF reversed[symmetric]])
  have prefix_value: "horner_sum (\<lambda>i. real (radix_fractional_digit b x i)) (real b)
       (rev [0..<k-z]) = real r"
    by (rule trans[OF mapped_sum trans[OF selected_sum trans[OF cast_sum selected_value]]])
  have decomp: "(real b)^(k-z) * frac x = real r + radix_fractional_tail b x (k-z)"
    using radix_fractional_prefix_decomposition[of b "k-z" x] by (simp only: prefix_value)
  have scaled_lower: "real r \<le> frac x * (real b)^(k-z)"
    using decomp radix_fractional_tail_bounds(1)[of b x "k-z"]
    by (simp only: mult.commute; linarith)
  have scaled_upper: "frac x * (real b)^(k-z) \<le> real r+1"
    using decomp radix_fractional_tail_bounds(2)[of b x "k-z"]
    by (simp only: mult.commute; linarith)
  have lower: "real r / (real b)^(k-z) \<le> frac x"
    by (rule iffD2[OF pos_divide_le_eq[OF positive]], rule scaled_lower)
  have upper: "frac x \<le> (real r+1) / (real b)^(k-z)"
    by (rule iffD2[OF pos_le_divide_eq[OF positive]], rule scaled_upper)
  show "real m * (real b)^w * real r / (real b)^(k-z) \<le> observed"
    using mult_left_mono[OF lower nonnegative] by (simp only: issued divide_inverse mult.assoc)
  show "observed \<le> real m * (real b)^w * (real r+1) / (real b)^(k-z)"
    using mult_left_mono[OF upper nonnegative] by (simp only: issued divide_inverse mult.assoc)
qed

text \<open>A source-issued endpoint may also have the all-maximal digit
tail. Unlike the canonical fractional-part orbit, this contract permits
that tail to equal one. The output and marker width remain source premises.\<close>

lemma radix_issued_closed_tail_interval:
  fixes b m w n r :: nat and source_value tail observed :: real
  assumes radix: "2 \<le> b"
    and tail: "0 \<le> tail" "tail \<le> 1"
    and source: "(real b)^n * source_value = real r + tail"
    and issued: "observed = real m * (real b)^w * source_value"
  shows "real m * (real b)^w * real r / (real b)^n \<le> observed"
    "observed \<le> real m * (real b)^w * (real r+1) / (real b)^n"
    "tail = 1 \<Longrightarrow> observed = real m * (real b)^w * (real r+1) / (real b)^n"
proof -
  have positive: "0 < (real b)^n" using radix by simp
  have nz: "(real b)^n \<noteq> 0" using positive by simp
  have nonnegative: "0 \<le> real m * (real b)^w" by simp
  have scaled_lower: "real r \<le> source_value * (real b)^n"
    using source tail(1) by (simp only: mult.commute; linarith)
  have scaled_upper: "source_value * (real b)^n \<le> real r+1"
    using source tail(2) by (simp only: mult.commute; linarith)
  have lower: "real r / (real b)^n \<le> source_value"
    by (rule iffD2[OF pos_divide_le_eq[OF positive]], rule scaled_lower)
  have upper: "source_value \<le> (real r+1) / (real b)^n"
    by (rule iffD2[OF pos_le_divide_eq[OF positive]], rule scaled_upper)
  show "real m * (real b)^w * real r / (real b)^n \<le> observed"
    using mult_left_mono[OF lower nonnegative] by (simp only: issued divide_inverse mult.assoc)
  show "observed \<le> real m * (real b)^w * (real r+1) / (real b)^n"
    using mult_left_mono[OF upper nonnegative] by (simp only: issued divide_inverse mult.assoc)
  have exact: "source_value = (real r+tail) / (real b)^n"
    using source nz by (simp add: nonzero_eq_divide_eq mult.commute)
  show "tail = 1 \<Longrightarrow> observed = real m * (real b)^w * (real r+1) / (real b)^n"
    by (simp only: issued exact divide_inverse mult.assoc)
qed

ML \<open>
  val checked = @{thms radix_issued_closed_tail_interval radix_lsf_product_residue radix_fractional_prefix_decomposition
    radix_lsf_two_tick_issued_interval radix_fractional_tail_bounds radix_fractional_digit_floor
    radix_fractional_tail_step radix_fractional_constant_tail_rational
    radix_irrational_reversed_prefix_nonconvergent radix_reversed_prefix_step radix_reversed_prefix_limit_digits_eventually_constant
    radix_horner_foldl radix_enclosure_floor radix_horner_digits_bound
    machin_radix_checked_horner_readout
    atan_floor_count_step atan_signed_floor_count_identity atan_floor_count_enclosure
    atan_nested_quotient_and_sticky atan_two_division_sticky
    atan_native_current_zero_guard atan_native_next_zero_guard};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Machin radix readout";
\<close>
end
