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

text \<open>For a nonconstant binary word, every rotation has a proper
periodic numerator. Its Euclidean digit is the actual first digit of the
rotation, and the next remainder is the value of the next rotation. The
word, including any leading zeros, determines the cut and denominator.\<close>

lemma binary_marked_value_below_ones:
  fixes word :: "int list"
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word"
  shows "binary_coefficient_value word < 2^length word-1"
  using digits zero
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons a tail)
  have digit: "a=0 \<or> a=1" and tail_digits: "set tail \<subseteq> {0,1}"
    using Cons.prems by auto
  have tail_bound: "binary_coefficient_value tail < (2::int)^length tail"
    using binary_marked_digit_word_bound[OF tail_digits] by blast
  show ?case
  proof (cases "a=0")
    case True
    then show ?thesis using tail_bound
      by (simp only: binary_coefficient_value.simps length_Cons power_Suc; linarith)
  next
    case False
    have one: "a=1" using digit False by blast
    have zero_tail: "0 \<in> set tail" using Cons.prems one by simp
    have strict: "binary_coefficient_value tail < (2::int)^length tail-1"
      by (rule Cons.IH[OF tail_digits zero_tail])
    show ?thesis using one strict
      by (simp only: binary_coefficient_value.simps length_Cons power_Suc; linarith)
  qed
qed

lemma binary_marked_value_positive:
  fixes word :: "int list"
  assumes digits: "set word \<subseteq> {0,1}" and one: "1 \<in> set word"
  shows "0 < binary_coefficient_value word"
  using digits one
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons a tail)
  have digit: "a=0 \<or> a=1" and tail_digits: "set tail \<subseteq> {0,1}"
    using Cons.prems by auto
  have lower: "0 \<le> binary_coefficient_value tail"
    using binary_marked_digit_word_bound[OF tail_digits] by blast
  show ?case
  proof (cases "a=1")
    case True
    then show ?thesis using lower by simp
  next
    case False
    have zero: "a=0" using digit False by blast
    have one_tail: "1 \<in> set tail" using Cons.prems zero by simp
    have positive: "0 < binary_coefficient_value tail"
      by (rule Cons.IH[OF tail_digits one_tail])
    show ?thesis using zero positive by simp
  qed
qed

lemma binary_marked_word_division_step:
  fixes d :: int and tail :: "int list"
  assumes digits: "set (d#tail) \<subseteq> {0,1}"
    and zero: "0 \<in> set (d#tail)" and one: "1 \<in> set (d#tail)"
  defines "denominator \<equiv> 2^(Suc (length tail))-1"
  shows "0 < binary_coefficient_value (rev (d#tail))"
    "binary_coefficient_value (rev (d#tail)) < denominator"
    "(2*binary_coefficient_value (rev (d#tail))) div denominator = d"
    "(2*binary_coefficient_value (rev (d#tail))) mod denominator =
      binary_coefficient_value (rev (tail@[d]))"
proof -
  let ?current = "binary_coefficient_value (rev (d#tail))"
  let ?following = "binary_coefficient_value (rev (tail@[d]))"
  have digit: "d=0 \<or> d=1" using digits by auto
  have current_digits: "set (rev (d#tail)) \<subseteq> {0,1}"
    and following_digits: "set (rev (tail@[d])) \<subseteq> {0,1}" using digits by auto
  have current_zero: "0 \<in> set (rev (d#tail))"
    and following_zero: "0 \<in> set (rev (tail@[d]))" using zero by auto
  have current_one: "1 \<in> set (rev (d#tail))" using one by simp
  have pow: "1 < (2::int)^(Suc (length tail))" by (rule one_less_power) simp_all
  have dpos: "0 < denominator" using pow unfolding denominator_def by linarith
  have next_bounds: "0 \<le> ?following" "?following < denominator"
    using binary_marked_digit_word_bound[OF following_digits]
      binary_marked_value_below_ones[OF following_digits following_zero]
    by (simp_all add: denominator_def)
  have decomposition: "2*?current = d*denominator + ?following"
    unfolding denominator_def
    by (simp add: binary_coefficient_append rev_append power_Suc algebra_simps)
  have quotient: "?following div denominator = 0"
    using next_bounds dpos by (simp add: div_pos_pos_trivial)
  have remainder: "?following mod denominator = ?following"
    using next_bounds dpos by (simp add: mod_pos_pos_trivial)
  show "0 < ?current" by (rule binary_marked_value_positive[OF current_digits current_one])
  show "?current < denominator"
    using binary_marked_value_below_ones[OF current_digits current_zero]
    by (simp add: denominator_def)
  show "(2*?current) div denominator = d"
    using digit dpos quotient by (subst decomposition) (auto simp: div_add_self1)
  show "(2*?current) mod denominator = ?following"
    using digit remainder by (subst decomposition) auto
qed

theorem binary_marked_rotating_period_issuer:
  fixes word :: "int list" and j :: nat
  assumes digits: "set word \<subseteq> {0,1}"
    and zero: "0 \<in> set word" and one: "1 \<in> set word"
  defines "denominator \<equiv> 2^length word-1"
    and "remainder \<equiv> \<lambda>n. binary_coefficient_value (rev (rotate n word))"
  shows "0 < remainder j" "remainder j < denominator"
    "(2*remainder j) div denominator = word ! (j mod length word)"
    "(2*remainder j) mod denominator = remainder (Suc j)"
    "remainder (length word) = remainder 0"
proof -
  have nonempty: "word \<noteq> []" using one by auto
  obtain d tail where shape: "rotate j word = d#tail"
    using nonempty by (cases "rotate j word") auto
  have rotated_digits: "set (d#tail) \<subseteq> {0,1}"
    and rotated_zero: "0 \<in> set (d#tail)" and rotated_one: "1 \<in> set (d#tail)"
    using digits zero one by (simp_all only: shape[symmetric] set_rotate)
  have width: "length word = Suc (length tail)" using shape by (metis length_Cons length_rotate)
  have den: "denominator = 2^(Suc (length tail))-1"
    unfolding denominator_def by (simp only: width)
  note step = binary_marked_word_division_step[OF rotated_digits rotated_zero rotated_one, folded den]
  show "0 < remainder j" using step(1) shape by (simp add: remainder_def)
  show "remainder j < denominator" using step(2) shape by (simp add: remainder_def)
  show "(2*remainder j) div denominator = word ! (j mod length word)"
    using step(3) shape hd_rotate_conv_nth[OF nonempty, of j]
    by (simp add: remainder_def)
  show "(2*remainder j) mod denominator = remainder (Suc j)"
    using step(4) shape by (simp add: remainder_def)
  show "remainder (length word) = remainder 0" by (simp add: remainder_def)
qed

theorem binary_marked_word_gcd_source:
  fixes word :: "int list"
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
  defines "v \<equiv> nat (binary_coefficient_value (rev word))"
    and "d \<equiv> (2::nat)^length word-1"
  shows "0 < gcd v d" "0 < v div gcd v d" "v div gcd v d < d div gcd v d"
    "coprime (d div gcd v d) (v div gcd v d)"
    "d = gcd v d * (d div gcd v d)"
    "binary_coefficient_value (rev word) = int (gcd v d * (v div gcd v d))"
proof -
  have valid: "set (rev word) \<subseteq> {0,1}" and has_zero: "0 \<in> set (rev word)"
    and has_one: "1 \<in> set (rev word)" using digits zero one by simp_all
  have positive: "0 < binary_coefficient_value (rev word)"
    by (rule binary_marked_value_positive[OF valid has_one])
  have bound: "binary_coefficient_value (rev word) < (2::int)^length word-1"
    using binary_marked_value_below_ones[OF valid has_zero] by simp
  have den_cast: "int d = (2::int)^length word-1" unfolding d_def by simp
  have v_cast: "int v = binary_coefficient_value (rev word)" using positive unfolding v_def by simp
  have vpositive: "0 < v" using positive v_cast by simp
  have proper: "v < d" using bound den_cast v_cast by simp
  note reduced = binary_marked_gcd_reduction[OF vpositive proper]
  show "0 < gcd v d" by (rule reduced(1))
  show "0 < v div gcd v d" by (rule reduced(2))
  show "v div gcd v d < d div gcd v d" by (rule reduced(3))
  show "coprime (d div gcd v d) (v div gcd v d)" by (rule reduced(4))
  show "d = gcd v d * (d div gcd v d)" by (rule reduced(5))
  show "binary_coefficient_value (rev word) = int (gcd v d * (v div gcd v d))"
    using v_cast reduced(6) by simp
qed

text \<open>The normalized rational's long-division digits are the
actual digits of the fixed-width marked source, including leading zeros.
The equality is mathematical: an implementation still needs its own
execution-refinement proof.\<close>

theorem binary_marked_reduced_source_issuer:
  fixes word :: "int list" and p q g j :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  shows "binary_coefficient_value (rev (rotate j word)) = int (g * ((2^j*p) mod q))"
    "word ! (j mod length word) = int ((2*((2^j*p) mod q)) div q)"
    "binary_coefficient_value (rev (rotate (Suc j) word)) =
      int (g * ((2*((2^j*p) mod q)) mod q))"
proof -
  let ?den = "(2::int)^length word-1"
  let ?source = "\<lambda>n. binary_coefficient_value (rev (rotate n word))"
  let ?r = "\<lambda>n. ((2::nat)^n*p) mod q"
  note issued = binary_marked_rotating_period_issuer[OF digits zero one]
  have den_cast: "?den = int (g*q)"
    using arg_cong[OF denominator, where f="int"] by simp
  have qpos: "0 < q" using proper by simp
  have gnonzero: "int g \<noteq> 0" using factor by simp
  have scale: "?source n = int (g * ?r n)" for n
  proof (induction n)
    case 0
    then show ?case using numerator proper by simp
  next
    case (Suc n)
    have nstep: "(2^(Suc n)*p) mod q = (2*((2^n*p) mod q)) mod q"
      by (simp add: power_Suc mod_mult_right_eq mult.assoc)
    have "?source (Suc n) = (2*?source n) mod ?den" by (rule issued(4)[symmetric])
    also have "... = int (g * ?r (Suc n))"
      using Suc.IH den_cast nstep
      by (simp add: zmod_int mod_mult_mult1 mult.assoc mult.left_commute mult.commute)
    finally show ?case .
  qed
  show "?source j = int (g * ?r j)" by (rule scale)
  have quotient: "(2*?source j) div ?den = int ((2*?r j) div q)"
    using scale[of j] den_cast gnonzero
    by (simp add: zdiv_int div_mult_mult1[OF gnonzero] mult.assoc mult.left_commute mult.commute)
  show "word ! (j mod length word) = int ((2*?r j) div q)"
    using issued(3)[of j] quotient by simp
  show "?source (Suc j) = int (g * ((2*?r j) mod q))"
    using issued(4)[of j] scale[of j] den_cast
    by (simp add: zmod_int mod_mult_mult1 mult.assoc mult.left_commute mult.commute)
qed

corollary binary_marked_reduced_source_first_step:
  fixes word :: "int list" and p q g :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  defines "first \<equiv> (LEAST n. 0 < n \<and> q dvd (2^n-1))"
  shows "0 < first" "first \<le> length word"
    "(2^first*p) mod q = p"
    "\<forall>j. 0 < j \<and> j < first \<longrightarrow> (2^j*p) mod q \<noteq> p"
    "word ! (j mod length word) = int ((2*((2^j*p) mod q)) div q)"
    "binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) =
      1+real p/real q + 2*(of_int (binary_coefficient_value word) / ((2::real)^length word-1))"
proof -
  have q: "1 < q" using proper by linarith
  have width: "0 < length word" using one by auto
  have period: "q dvd (2^length word-1)" using denominator by simp
  note first_return = binary_marked_first_reduced_return[OF q proper coprime width period, folded first_def]
  show "0 < first" "first \<le> length word" "(2^first*p) mod q = p"
    "\<forall>j. 0 < j \<and> j < first \<longrightarrow> (2^j*p) mod q \<noteq> p"
    using first_return by blast+
  show "word ! (j mod length word) = int ((2*((2^j*p) mod q)) div q)"
    by (rule binary_marked_reduced_source_issuer(2)[OF digits zero one proper factor denominator numerator])
  show "binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) =
      1+real p/real q + 2*(of_int (binary_coefficient_value word) / ((2::real)^length word-1))"
    by (simp add: binary_periodic_marked_step_def)
qed

text \<open>Reduced quotients can be substituted into the source limit
without changing either the marked reflection or its fixed width. The error
bounds are supplied by the floor-prefix source owner. The second physical
width is asserted only under the exact no-carry inequality below.\<close>

lemma binary_marked_reduced_source_ratio:
  fixes word :: "int list" and p q g :: nat
  assumes factor: "0 < g" and proper: "0 < p" "p < q"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  shows "real p/real q = of_int (binary_coefficient_value (rev word)) /
    ((2::real)^length word-1)"
proof -
  have den: "(2::real)^length word-1 = real (g*q)"
    using arg_cong[OF denominator, where f=real] by simp
  have nz: "real g \<noteq> 0" using factor by simp
  show ?thesis using numerator nz by (simp add: den)
qed

lemma binary_marked_reduced_no_carry:
  fixes word :: "int list" and p q g :: nat
  assumes digits: "set word \<subseteq> {0,1}"
    and factor: "0 < g" and proper: "0 < p" "p < q"
    and denominator: "(2::nat)^length word-1 = g*q"
    and guard: "int (g*p)+2*binary_coefficient_value word < int (g*q)"
  shows "1 < binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1))"
    "binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) < 2"
proof -
  have gpos: "0 < real g" and qpos: "0 < real q" using factor proper by simp_all
  have den: "(2::real)^length word-1 = real (g*q)"
    using arg_cong[OF denominator, where f=real] by simp
  have denpos: "0 < real (g*q)" using gpos qpos by simp
  have vnonnegative: "0 \<le> binary_coefficient_value word"
    using binary_marked_digit_word_bound[OF digits] by blast
  have cast_guard: "(of_int (int (g*p)+2*binary_coefficient_value word)::real) < of_int (int (g*q))"
    using guard by (simp only: of_int_less_iff)
  have fraction: "real p/real q = real (g*p)/real (g*q)" using gpos by simp
  have normalized: "(real (g*p)+2*of_int (binary_coefficient_value word))/real (g*q) < 1"
    using cast_guard denpos by (simp add: divide_less_eq)
  have positive_fraction: "0 < real p/real q" using proper qpos by simp
  have nonnegative_reflection: "0 \<le> of_int (binary_coefficient_value word) / real (g*q)"
    using vnonnegative denpos by simp
  show "1 < binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1))"
    using positive_fraction nonnegative_reflection
    by (simp only: binary_periodic_marked_step_def den power_one_right; linarith)
  show "binary_periodic_marked_step 1 (1+real p/real q)
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) < 2"
    using normalized
    by (simp only: binary_periodic_marked_step_def den fraction power_one_right
        add_divide_distrib times_divide_eq_right; linarith)
qed

theorem binary_marked_reduced_issued_limit:
  fixes f :: real and word :: "nat \<Rightarrow> int list" and p q g :: "nat \<Rightarrow> nat"
  assumes digits: "\<And>n. set (word n) \<subseteq> {0,1}"
    and zero: "\<And>n. 0 \<in> set (word n)" and one: "\<And>n. 1 \<in> set (word n)"
    and proper: "\<And>n. 0 < p n" "\<And>n. p n < q n" and factor: "\<And>n. 0 < g n"
    and denominator: "\<And>n. (2::nat)^length (word n)-1 = g n*q n"
    and numerator: "\<And>n. binary_coefficient_value (rev (word n)) = int (g n*p n)"
    and source_error: "\<And>n. \<bar>of_int (binary_coefficient_value (rev (word n))) /
      ((2::real)^length (word n)-1)-f\<bar> \<le> (1/2::real)^n"
    and reflected_error: "\<And>n. \<bar>of_int (binary_coefficient_value (word n)) /
      ((2::real)^length (word n)-1)\<bar> \<le> (1/2::real)^n"
  shows "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
proof -
  show "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    by (rule binary_marked_reduced_source_issuer(2)
      [OF digits zero one proper factor denominator numerator])
  have ratio: "real (p n)/real (q n) = of_int (binary_coefficient_value (rev (word n))) /
      ((2::real)^length (word n)-1)" for n
    by (rule binary_marked_reduced_source_ratio[OF factor proper denominator numerator])
  note limit = binary_marked_limits_from_errors(4)[OF source_error reflected_error]
  show "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
    using limit by (simp only: binary_periodic_marked_step_def ratio power_one_right)
qed

text \<open>The actual affine-root issuer preflights the open interval
(1,2) using signed integer comparisons and squares. Equality at either
boundary refuses. This is the mathematical guard, not Python execution or
a resource-budget certificate.\<close>

theorem binary_marked_affine_source_range_guard:
  fixes a b c d :: int
  assumes b: "0 \<le> b" and c: "0 \<le> c" and d: "0 < d"
  shows "(1 < (of_int a + of_int b * sqrt (of_int c)) / of_int d \<and>
      (of_int a + of_int b * sqrt (of_int c)) / of_int d < (2::real))
    \<longleftrightarrow> \<not> (2*d-a \<le> 0 \<or>
      (0 \<le> d-a \<and> b*b*c \<le> (d-a)^2) \<or> (2*d-a)^2 \<le> b*b*c)"
proof -
  let ?D = "of_int d :: real"
  let ?L = "of_int (d-a) :: real"
  let ?H = "of_int (2*d-a) :: real"
  let ?V = "(of_int b :: real) * sqrt (of_int c)"
  have D: "0 < ?D" using d by simp
  have V: "0 \<le> ?V" using b c by simp
  have root: "(sqrt (of_int c :: real))^2 = of_int c" using c by simp
  have square: "?V^2 = (of_int (b*b*c) :: real)"
  proof -
    have "?V^2 = (of_int b :: real)^2 * (sqrt (of_int c))^2"
      by (simp only: power_mult_distrib)
    also have "... = (of_int b :: real)^2 * of_int c"
      by (simp only: root)
    also have "... = (of_int (b*b*c) :: real)"
      by (simp only: power2_eq_square of_int_mult)
    finally show ?thesis .
  qed
  have lower_value: "(1::real) < (of_int a + ?V)/?D \<longleftrightarrow> ?L < ?V"
    using D by (simp only: pos_less_divide_eq of_int_diff; linarith)
  have upper_value: "(of_int a + ?V)/?D < (2::real) \<longleftrightarrow> ?V < ?H"
    using D by (simp only: pos_divide_less_eq of_int_diff of_int_mult of_int_numeral; linarith)
  have lower_square: "?V \<le> ?L \<longleftrightarrow> (0 \<le> ?L \<and> ?V^2 \<le> ?L^2)"
  proof
    assume bound: "?V \<le> ?L"
    have nonnegative: "0 \<le> ?L" using V bound by linarith
    have "?V^2 \<le> ?L^2" by (rule power_mono[OF bound V])
    then show "0 \<le> ?L \<and> ?V^2 \<le> ?L^2" using nonnegative by blast
  next
    assume "0 \<le> ?L \<and> ?V^2 \<le> ?L^2"
    then show "?V \<le> ?L" by (blast intro: power2_le_imp_le)
  qed
  have upper_square: "?V < ?H \<longleftrightarrow> (0 < ?H \<and> ?V^2 < ?H^2)"
  proof
    assume bound: "?V < ?H"
    have positive: "0 < ?H" using V bound by linarith
    have "?V^2 < ?H^2" by (rule power_strict_mono[OF bound V]) simp
    then show "0 < ?H \<and> ?V^2 < ?H^2" using positive by blast
  next
    assume "0 < ?H \<and> ?V^2 < ?H^2"
    then show "?V < ?H" by (auto intro: power2_less_imp_less)
  qed
  have lower_cast: "(?V^2 \<le> ?L^2) \<longleftrightarrow> b*b*c \<le> (d-a)^2"
    by (simp only: square of_int_power[symmetric] of_int_le_iff)
  have upper_cast: "(?V^2 < ?H^2) \<longleftrightarrow> b*b*c < (2*d-a)^2"
    by (simp only: square of_int_power[symmetric] of_int_less_iff)
  have Lsign: "(0 \<le> ?L) \<longleftrightarrow> 0 \<le> d-a" by simp
  have Hcast: "(of_int (0::int) :: real) < ?H \<longleftrightarrow> 0 < 2*d-a"
    by (rule of_int_less_iff)
  have Hsign: "(0 < ?H) \<longleftrightarrow> 0 < 2*d-a" using Hcast by (simp only: of_int_0)
  show ?thesis using lower_value upper_value lower_square upper_square lower_cast upper_cast Lsign Hsign
    by (auto; linarith)
qed

ML \<open>
  val checked = @{thms binary_marked_tiling_def binary_marked_least_tiling_def
    binary_marked_least_tiling_reflection binary_marked_least_tiling_nonconstant
    binary_marked_euclidean_period binary_marked_euclidean_terminal_cases
    binary_marked_reduced_remainder_scale binary_marked_coprime_return_iff
    binary_marked_first_reduced_return binary_marked_gcd_reduction binary_marked_value_below_ones
    binary_marked_value_positive binary_marked_word_division_step
    binary_marked_rotating_period_issuer binary_marked_word_gcd_source binary_marked_reduced_source_issuer
    binary_marked_reduced_source_first_step binary_marked_reduced_source_ratio
    binary_marked_reduced_no_carry binary_marked_reduced_issued_limit
    binary_marked_affine_source_range_guard};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted binary marked issuer";
\<close>
end
