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

ML \<open>
  val checked = @{thms radix_horner_foldl radix_enclosure_floor radix_horner_digits_bound
    machin_radix_checked_horner_readout
    atan_floor_count_step atan_signed_floor_count_identity atan_floor_count_enclosure
    atan_nested_quotient_and_sticky atan_two_division_sticky
    atan_native_current_zero_guard atan_native_next_zero_guard};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Machin radix readout";
\<close>
end
