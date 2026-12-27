theory Reverse_Binary_Marked_Issuer
  imports Reverse_Binary_Marked_Limits
begin

text \<open>The least anchored tiling is selected from actual whole-word
repetitions. No rotation or integer interpretation is used, so leading zeros
remain in the selected period. This is a mathematical selector; its connection
to an executable period finder is a separate refinement obligation.\<close>

definition binary_marked_tiling :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "binary_marked_tiling word n \<longleftrightarrow>
    0 < n \<and> n \<le> length word \<and>
      (\<exists>copies>0. word = concat (replicate copies (take n word)))"

definition binary_marked_least_tiling :: "int list \<Rightarrow> nat" where
  "binary_marked_least_tiling word = (LEAST n. binary_marked_tiling word n)"

theorem binary_marked_least_tiling_reflection:
  fixes word :: "int list"
  assumes nonempty: "word \<noteq> []"
  obtains period copies where
    "period = take (binary_marked_least_tiling word) word"
    "period \<noteq> []" "0 < copies"
    "word = concat (replicate copies period)"
    "\<And>n. binary_marked_tiling word n \<Longrightarrow> binary_marked_least_tiling word \<le> n"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
proof -
  have candidate: "binary_marked_tiling word (length word)"
    using nonempty unfolding binary_marked_tiling_def by (intro conjI exI[of _ 1]) auto
  have selected: "binary_marked_tiling word (binary_marked_least_tiling word)"
    unfolding binary_marked_least_tiling_def by (rule LeastI[where P="binary_marked_tiling word", OF candidate])
  obtain copies where copies: "0 < copies"
    and cut: "word = concat (replicate copies (take (binary_marked_least_tiling word) word))"
    and positive: "0 < binary_marked_least_tiling word"
    using selected unfolding binary_marked_tiling_def by blast
  let ?period = "take (binary_marked_least_tiling word) word"
  have period: "?period \<noteq> []" using nonempty positive by simp
  have least: "binary_marked_least_tiling word \<le> n" if "binary_marked_tiling word n" for n
    unfolding binary_marked_least_tiling_def by (rule Least_le[where P="binary_marked_tiling word", OF that])
  have reflected: "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev ?period)) / ((2::real)^length ?period-1)"
    by (rule binary_marked_checked_period_reduction[OF cut period copies])
  show thesis by (rule that[OF refl period copies cut least reflected])
qed

lemma binary_marked_least_tiling_nonconstant:
  fixes word period :: "int list"
  assumes cut: "word = concat (replicate copies period)" and copies: "0 < copies"
    and zero: "0 \<in> set word" and one: "1 \<in> set word"
  shows "0 \<in> set period" "1 \<in> set period"
  using cut copies zero one by (cases copies; auto)+

text \<open>A normalized nonzero proper rational admits an exact binary
long-division stream. Any positive exponent whose Mersenne number is a
multiple of the denominator returns the source remainder. The zero remainder
terminates; the unit numerator is outside the proper fractional domain and
has a distinct quotient at its first division.\<close>

theorem binary_marked_euclidean_period:
  fixes p q k :: nat
  assumes q: "1 < q" and proper: "0 < p" "p < q"
    and divides: "q dvd (2^k-1)"
  defines "r \<equiv> \<lambda>j. ((2::nat)^j*p) mod q"
  shows "r 0 = p"
    "r j < q"
    "(2*r j) div q < 2"
    "r (Suc j) = (2*r j) mod q"
    "r k = p"
proof -
  have qpos: "0 < q" using q by simp
  have bound: "r j < q" unfolding r_def by (rule mod_less_divisor[OF qpos])
  have double: "2*r j < 2*q" using bound by simp
  have lower: "1 \<le> (2::nat)^k" by simp
  have residue: "(2::nat)^k mod q = 1 mod q"
    by (rule mod_eq_dvd_iff_nat[OF lower, THEN iffD2, OF divides])
  have modpower: "(2::nat)^k mod q = 1"
    by (rule trans[OF residue mod_less[OF q]])
  show "r 0 = p" unfolding r_def using proper by simp
  show "r j < q" by (rule bound)
  show "(2*r j) div q < 2" using double qpos
    by (simp add: div_less_iff_less_mult mult.commute)
  show "r (Suc j) = (2*r j) mod q"
    unfolding r_def by (simp add: power_Suc mod_mult_right_eq mult.assoc)
  show "r k = p" unfolding r_def
    by (subst mod_mult_left_eq[symmetric], subst modpower, simp add: proper)
qed

lemma binary_marked_euclidean_terminal_cases:
  fixes q :: nat
  assumes "0 < q"
  shows "(2*0) div q = 0" "(2*0) mod q = 0"
    "(2*q) div q = 2" "(2*q) mod q = 0" "\<not> q < q"
  using assms by simp_all

text \<open>Reduction by a positive common factor preserves each Euclidean
quotient digit and scales each remainder. For a coprime proper fraction,
a return is exactly a divisibility condition on the exponent; hence the
least positive such exponent is its first return, not merely a period.\<close>

lemma binary_marked_reduced_remainder_scale:
  fixes p q g j :: nat
  assumes factor: "0 < g"
  shows "((2^j*(p*g)) mod (q*g)) = (((2^j*p) mod q)*g)"
    "(2*(p*g)) div (q*g) = (2*p) div q"
    "(2*(p*g)) mod (q*g) = ((2*p) mod q)*g"
proof -
  have nonzero: "g \<noteq> 0" using factor by simp
  show "((2^j*(p*g)) mod (q*g)) = (((2^j*p) mod q)*g)"
    by (simp only: mult.assoc[symmetric] mod_mult_mult2)
  show "(2*(p*g)) div (q*g) = (2*p) div q"
    by (simp only: mult.assoc[symmetric] div_mult_mult2[OF nonzero])
  show "(2*(p*g)) mod (q*g) = ((2*p) mod q)*g"
    by (simp only: mult.assoc[symmetric] mod_mult_mult2)
qed

lemma binary_marked_coprime_return_iff:
  fixes p q n :: nat
  assumes q: "1 < q" and proper: "0 < p" "p < q" and coprime: "coprime q p"
  shows "((2^n*p) mod q = p) \<longleftrightarrow> q dvd (2^n-1)"
proof
  assume returned: "(2^n*p) mod q = p"
  have power: "1 \<le> (2::nat)^n" by simp
  have lower: "p \<le> 2^n*p" using mult_le_mono2[OF power, of p] by simp
  have equal_mod: "(2^n*p) mod q = p mod q" using returned proper by simp
  have product: "q dvd 2^n*p-p"
    using equal_mod mod_eq_dvd_iff_nat[OF lower] by blast
  have factored: "q dvd (2^n-1)*p"
    using product by (simp only: diff_mult_distrib mult_1)
  show "q dvd (2^n-1)"
    using factored coprime_dvd_mult_left_iff[OF coprime] by blast
next
  assume divides: "q dvd (2^n-1)"
  show "(2^n*p) mod q = p"
    by (rule binary_marked_euclidean_period(5)[OF q proper divides])
qed

theorem binary_marked_first_reduced_return:
  fixes p q width :: nat
  assumes q: "1 < q" and proper: "0 < p" "p < q" and coprime: "coprime q p"
    and width: "0 < width" and period: "q dvd (2^width-1)"
  defines "first \<equiv> (LEAST n. 0 < n \<and> q dvd (2^n-1))"
  shows "0 < first" "first \<le> width" "(2^first*p) mod q = p"
    "\<forall>j. 0 < j \<and> j < first \<longrightarrow> (2^j*p) mod q \<noteq> p"
proof -
  have candidate: "0 < width \<and> q dvd (2^width-1)" using width period by simp
  have selected: "0 < first \<and> q dvd (2^first-1)"
    unfolding first_def by (rule LeastI[where P="\<lambda>n. 0 < n \<and> q dvd (2^n-1)", OF candidate])
  have least: "first \<le> j" if "0 < j" "q dvd (2^j-1)" for j
    unfolding first_def by (rule Least_le) (use that in simp)
  show "0 < first" using selected by simp
  show "first \<le> width" by (rule least[OF width period])
  show "(2^first*p) mod q = p"
    using selected binary_marked_coprime_return_iff[OF q proper coprime, of first] by blast
  show "\<forall>j. 0 < j \<and> j < first \<longrightarrow> (2^j*p) mod q \<noteq> p"
  proof (intro allI impI)
    fix j
    assume range: "0 < j \<and> j < first"
    show "(2^j*p) mod q \<noteq> p"
    proof
      assume returned: "(2^j*p) mod q = p"
      have divides: "q dvd (2^j-1)"
        using binary_marked_coprime_return_iff[OF q proper coprime, of j] returned by blast
      have "first \<le> j" by (rule least) (use range divides in auto)
      with range show False by simp
    qed
  qed
qed

lemma binary_marked_gcd_reduction:
  fixes v d :: nat
  assumes proper: "0 < v" "v < d"
  shows "0 < gcd v d"
    "0 < v div gcd v d"
    "v div gcd v d < d div gcd v d"
    "coprime (d div gcd v d) (v div gcd v d)"
    "d = gcd v d * (d div gcd v d)"
    "v = gcd v d * (v div gcd v d)"
proof -
  let ?g = "gcd v d"
  have gpos: "0 < ?g" using proper by simp
  have veq: "v = ?g * (v div ?g)" by simp
  have deq: "d = ?g * (d div ?g)" by simp
  have quotient_nonzero: "v div ?g \<noteq> 0"
  proof
    assume zero: "v div ?g = 0"
    have "v = 0" using veq by (simp only: zero mult_0)
    with proper show False by simp
  qed
  have vpos: "0 < v div ?g" using quotient_nonzero by simp
  have product_less: "?g * (v div ?g) < ?g * (d div ?g)"
    using proper(2) by (simp only: veq[symmetric] deq[symmetric])
  have smaller: "v div ?g < d div ?g"
    by (rule conjunct2[OF mult_less_cancel1[THEN iffD1, OF product_less]])
  have cop: "coprime (v div ?g) (d div ?g)"
    by (rule div_gcd_coprime) (use proper in auto)
  show "0 < ?g" by (rule gpos)
  show "0 < v div ?g" by (rule vpos)
  show "v div ?g < d div ?g" by (rule smaller)
  show "coprime (d div ?g) (v div ?g)" using cop by (simp add: coprime_commute)
  show "d = ?g * (d div ?g)" by (rule deq)
  show "v = ?g * (v div ?g)" by (rule veq)
qed

ML \<open>
  val checked = @{thms binary_marked_tiling_def binary_marked_least_tiling_def
    binary_marked_least_tiling_reflection binary_marked_least_tiling_nonconstant
    binary_marked_euclidean_period binary_marked_euclidean_terminal_cases
    binary_marked_reduced_remainder_scale binary_marked_coprime_return_iff
    binary_marked_first_reduced_return binary_marked_gcd_reduction};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted binary marked issuer";
\<close>
end
