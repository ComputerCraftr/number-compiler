theory Reverse_Binary_Marked_Limits
  imports Complex_Main Shared_Carry_Dynamics.Shared_Carry_Tape
begin

text \<open>These equations describe the marked period numerators and the first
three clock positions. The periodic owner must separately establish its word
reversal and canonical phase. No statement here identifies marked zero with
the scalar integer route or refines the Python implementation.\<close>

lemma binary_repeated_word_reversal:
  "rev (concat (replicate k word)) = concat (replicate k (rev word))"
  by (simp add: rev_concat)

text \<open>The repeated-word identity preserves the supplied cut and width;
it does not establish that a rational issuer selects that cut or period.\<close>

text \<open>The fixed cut is retained even when a supplied period is a
repetition. These identities use the shared least-significant-first value
owner; they do not assume that an arbitrary word is the issuer's canonical
period.\<close>

lemma binary_marked_repeat_cross_product:
  "binary_coefficient_value (concat (replicate n word)) * (2^length word-1) =
    binary_coefficient_value word * ((2^length word)^n-1)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?q = "(2::int)^length word"
  let ?v = "binary_coefficient_value word"
  let ?tail = "binary_coefficient_value (concat (replicate n word))"
  have "(?v+?q*?tail)*(?q-1) = ?v*(?q-1)+?q*(?tail*(?q-1))"
    by (simp add: algebra_simps)
  also have "... = ?v*(?q-1)+?q*(?v*(?q^n-1))"
    by (simp only: Suc.IH)
  also have "... = ?v*(?q^(Suc n)-1)"
    by (simp add: power_Suc algebra_simps)
  finally show ?case
    by (simp only: replicate.simps concat.simps binary_coefficient_append)
qed

lemma binary_marked_repeat_reflected_cross_product:
  "binary_coefficient_value (rev (concat (replicate n word))) * (2^length word-1) =
    binary_coefficient_value (rev word) * ((2^length word)^n-1)"
  using binary_marked_repeat_cross_product[where word="rev word" and n=n]
  by (simp only: binary_repeated_word_reversal length_rev)

lemma binary_marked_repeat_reflected_ratio:
  assumes base: "(2::real)^length word \<noteq> 1"
    and repeated: "((2::real)^length word)^n \<noteq> 1"
  shows "of_int (binary_coefficient_value (rev (concat (replicate n word)))) /
      (((2::real)^length word)^n-1) =
    of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
proof -
  note cast = arg_cong[OF binary_marked_repeat_reflected_cross_product[where word=word and n=n],
    where f="of_int :: int \<Rightarrow> real"]
  have cross: "of_int (binary_coefficient_value (rev (concat (replicate n word)))) *
      ((2::real)^length word-1) = of_int (binary_coefficient_value (rev word)) *
      (((2::real)^length word)^n-1)"
    using cast by simp
  show ?thesis using cross base repeated by (simp add: field_simps)
qed

corollary binary_marked_nonempty_repeated_period:
  assumes word: "word \<noteq> []" and copies: "0 < n"
  shows "of_int (binary_coefficient_value (rev (concat (replicate n word)))) /
      (((2::real)^length word)^n-1) =
    of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
proof -
  have length: "0 < length word" using word by simp
  have base: "1 < (2::real)^length word" by (rule one_less_power) (use length in auto)
  have repeated: "1 < ((2::real)^length word)^n" by (rule one_less_power[OF base copies])
  show ?thesis by (rule binary_marked_repeat_reflected_ratio) (use base repeated in auto)
qed

text \<open>A reduced period is accepted only with an exact whole-word
repetition witness. Its cut remains at the same word boundary; the theorem
makes no claim that an unverified shorter word is primitive.\<close>

lemma binary_marked_checked_period_reduction:
  fixes issued period :: "int list"
  assumes cut: "issued = concat (replicate copies period)"
    and nonempty: "period \<noteq> []" and copies: "0 < copies"
  shows "of_int (binary_coefficient_value (rev issued)) /
      ((2::real)^length issued-1) =
    of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
proof -
  have lengths: "length issued = copies * length period"
    using cut by (simp only: binary_carry_word_repeat_length)
  have powers: "(2::real)^length issued = ((2::real)^length period)^copies"
    by (simp only: lengths mult.commute[of copies] power_mult)
  show ?thesis
    by (subst powers, subst cut, rule binary_marked_nonempty_repeated_period[OF nonempty copies])
qed

lemma binary_marked_half_prefix_phase:
  fixes B P :: nat
  assumes positive: "0 < B" and bound: "P < 2*B"
  shows "(2*P) div (2*B) = (if P < B then 0 else 1)"
proof (cases "P < B")
  case True
  then show ?thesis by simp
next
  case False
  have nonzero: "B \<noteq> 0" using positive by simp
  have difference: "P-B < B" and split: "B+(P-B) = P" using False bound by arith+
  have quotient: "P div B = 1"
    using div_add_self1[OF nonzero, where a="P-B"] difference split by simp
  show ?thesis using False quotient by simp
qed

corollary binary_marked_half_prefix_equal:
  assumes "0 < B"
  shows "(2*B) div (2*B) = (1::nat)"
  using assms by simp

lemma binary_marked_zero_word_value:
  "binary_coefficient_value (replicate n 0) = 0"
  by (induction n) simp_all

lemma binary_marked_wide_second_reverse_value:
  fixes Q R :: "int list" and h :: int
  assumes lengths: "length Q = n" "length R = n"
  shows "binary_coefficient_value (Q @ R @ replicate m 0 @ [h]) =
    binary_coefficient_value Q + 2^n*binary_coefficient_value R + 2^(2*n+m)*h"
proof -
  have exponent: "2*n+m = n+n+m" by arith
  show ?thesis unfolding exponent
    using lengths by (simp add: binary_coefficient_append binary_marked_zero_word_value
        power_add algebra_simps)
qed

lemma binary_marked_original_second_reverse_value:
  fixes Q R :: "int list" and h :: int
  assumes lengths: "length Q+1 = n" "length R = n"
  shows "binary_coefficient_value (Q @ R @ [0,h]) =
    binary_coefficient_value Q + 2^(n-1)*binary_coefficient_value R + 2^(2*n)*h"
proof -
  have q: "length Q = n-1" using lengths by arith
  have exponents: "length Q+length R+1 = 2*n" using lengths by arith
  have valuation: "binary_coefficient_value (Q @ R @ [0,h]) =
      binary_coefficient_value Q + 2^(length Q)*binary_coefficient_value R +
        2^(length Q+length R+1)*h"
    by (simp add: binary_coefficient_append power_add algebra_simps)
  note expanded = valuation[unfolded exponents]
  show ?thesis using expanded by (simp only: q)
qed

lemma binary_marked_second_reflected_words:
  "rev (Q @ R @ replicate m z @ [h]) = h # replicate m z @ rev R @ rev Q"
  "rev (Q @ R @ [z,h]) = h # z # rev R @ rev Q"
  by (simp_all add: rev_append append_assoc)

text \<open>The source prefix and its fixed-width reversal share a binary
digit bound. The following value equations derive the second numerator from
the actual ordered word; h is its final carried bit.\<close>

lemma binary_marked_digit_word_bound:
  assumes digits: "set word \<subseteq> {0,1}"
  shows "0 \<le> binary_coefficient_value word \<and>
    binary_coefficient_value word < (2::int)^length word"
  using digits
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons a rest)
  have digit: "a=0 \<or> a=1" and rest: "set rest \<subseteq> {0,1}"
    using Cons.prems by auto
  have digit_lower: "0 \<le> a" and digit_upper: "a \<le> 1" using digit by auto
  have lower: "0 \<le> binary_coefficient_value rest"
    and upper: "binary_coefficient_value rest < (2::int)^length rest"
    using Cons.IH[OF rest] by blast+
  show ?case
    using digit_lower digit_upper lower upper
    by (simp only: binary_coefficient_value.simps length_Cons power_Suc; intro conjI; linarith)
qed

lemma binary_marked_second_word_value:
  fixes Q R :: "int list" and h :: int
  shows "binary_coefficient_value (rev (Q @ R @ [0,h])) =
    4*(2^length R * binary_coefficient_value (rev Q) +
      binary_coefficient_value (rev R)) + h"
  by (simp add: rev_append binary_coefficient_append algebra_simps)

lemma binary_marked_original_second_word_value:
  fixes Q R :: "int list" and h :: int
  shows "binary_coefficient_value (rev (Q @ R @ [0,h])) =
    2*(2^length R) * binary_coefficient_value (rev (Q @ [0])) +
      4*binary_coefficient_value (rev R) + h"
  by (simp add: binary_coefficient_append rev_append algebra_simps)

lemma binary_marked_integer_half_phase:
  fixes B P h Q :: int
  assumes "0 < B" "0 < P" "P < 2*B"
  defines "h \<equiv> if P<B then 0 else 1"
    and "Q \<equiv> 2*P-h*(2*B)"
  shows "h=0 \<or> h=1" "0 \<le> Q" "Q+2 \<le> 2*B"
  using assms unfolding Q_def h_def by (cases "P<B"; simp_all; linarith)+

lemma binary_marked_integer_half_quotient:
  fixes A B P :: int
  assumes scale: "A = 2*B" and positive: "0 < B" and prefix: "0 \<le> P" "P < A"
  shows "(2*P) div A = (if P<B then 0 else 1)"
proof -
  have apos: "0 < A" using scale positive by linarith
  have nonzero: "A \<noteq> 0" using apos by simp
  show ?thesis
  proof (cases "P<B")
    case True
    have lower: "0 \<le> 2*P" and upper: "2*P < A" using True prefix scale by linarith+
    have "(2*P) div A = 0" by (rule div_pos_pos_trivial[OF lower upper])
    then show ?thesis using True by simp
  next
    case False
    have lower: "0 \<le> 2*P-A" and upper: "2*P-A < A" using False prefix scale by linarith+
    have tail: "(2*P-A) div A = 0" by (rule div_pos_pos_trivial[OF lower upper])
    have split: "A+(2*P-A) = 2*P" by simp
    have "(2*P) div A = 1"
      using div_add_self1[OF nonzero, where a="2*P-A"] tail split by simp
    then show ?thesis using False by simp
  qed
qed

text \<open>For either zero-padding width, these bounds prove that the
first fractional sum is proper and that the carried second numerator is
strictly inside its period denominator. The original word uses the even
Q bound to avoid a hidden carry at the shorter cut.\<close>

lemma binary_marked_two_cut_normalization:
  fixes A B P R h Q :: int
  assumes scale: "A = 2*B" and positive: "0 < B" "0 < P"
    and prefix: "P < A" and reverse: "0 \<le> R" "R < A"
    and h_value: "h = (if P<B then 0 else 1)"
    and q_value: "Q = 2*P-h*A"
  shows "h=0 \<or> h=1" "0 \<le> Q" "Q+2 \<le> A"
    "0 < 2*A*P+2*R" "2*A*P+2*R < 2*A*A-1"
    "0 < 4*A*P+2*R" "4*A*P+2*R < 4*A*A-1"
    "0 < 2*A*Q+4*R+h" "2*A*Q+4*R+h < 2*A*A-1"
    "0 < 4*(A*Q+R)+h" "4*(A*Q+R)+h < 4*A*A-1"
    "2*(2*A*P)+4*R = h*(2*A*A-1) + (2*A*Q+4*R+h)"
    "2*(4*A*P)+4*R = h*(4*A*A-1) + (4*(A*Q+R)+h)"
proof -
  have apos: "0 < A" using scale positive by linarith
  have h: "h=0 \<or> h=1" and qlow: "0 \<le> Q" and qhigh: "Q+2 \<le> A"
    using positive prefix scale unfolding q_value h_value by (cases "P<B"; simp_all; linarith)+
  have pbound: "P \<le> A-1" and rbound: "R \<le> A-1" and qbound: "Q \<le> A-2"
    using prefix reverse qhigh by linarith+
  have ap: "A*P \<le> A*A-A"
  proof -
    have "A*P \<le> A*(A-1)" by (rule mult_left_mono[OF pbound]) (use apos in linarith)
    then show ?thesis by (simp add: algebra_simps)
  qed
  have aq: "A*Q \<le> A*A-2*A"
  proof -
    have "A*Q \<le> A*(A-2)" by (rule mult_left_mono[OF qbound]) (use apos in linarith)
    then show ?thesis by (simp add: algebra_simps)
  qed
  have appos: "0 < A*P" by (rule mult_pos_pos) (use apos positive in auto)
  have aqnonnegative: "0 \<le> A*Q" by (rule mult_nonneg_nonneg) (use apos qlow in auto)
  have q_or_h: "0 < Q \<or> h=1"
    using positive scale unfolding q_value h_value by (auto split: if_splits; linarith)
  have product_or_h: "0 < A*Q \<or> h=1"
    using q_or_h apos by (auto intro: mult_pos_pos)
  show "h=0 \<or> h=1" by (rule h)
  show "0 \<le> Q" by (rule qlow)
  show "Q+2 \<le> A" by (rule qhigh)
  have first_bounds: "0 < 2*A*P+2*R \<and> 2*A*P+2*R < 2*A*A-1 \<and>
      0 < 4*A*P+2*R \<and> 4*A*P+2*R < 4*A*A-1"
    using appos ap reverse rbound apos by (simp only: mult.assoc; intro conjI; linarith)
  show "0 < 2*A*P+2*R" "2*A*P+2*R < 2*A*A-1"
    "0 < 4*A*P+2*R" "4*A*P+2*R < 4*A*A-1"
    using first_bounds by blast+
  have h_bounds: "0 \<le> h" "h \<le> 1" using h by auto
  have occupied: "1 \<le> A*Q+h"
    using product_or_h
  proof
    assume "0 < A*Q" then show ?thesis using h_bounds by linarith
  next
    assume "h=1" then show ?thesis using aqnonnegative by linarith
  qed
  show "0 < 2*A*Q+4*R+h"
    using occupied aqnonnegative reverse(1) by (simp only: mult.assoc; linarith)
  show "2*A*Q+4*R+h < 2*A*A-1"
    using aq rbound h_bounds(2) by (simp only: mult.assoc; linarith)
  have expanded: "4*(A*Q+R)+h = 4*(A*Q)+4*R+h" by (simp only: distrib_left)
  have lower: "0 < 4*(A*Q)+4*R+h"
    using occupied aqnonnegative reverse(1) by linarith
  show "0 < 4*(A*Q+R)+h" unfolding expanded by (rule lower)
  show "4*(A*Q+R)+h < 4*A*A-1"
    unfolding expanded using aq rbound h_bounds(2) apos by (simp only: mult.assoc; linarith)
  show "2*(2*A*P)+4*R = h*(2*A*A-1) + (2*A*Q+4*R+h)"
    "2*(4*A*P)+4*R = h*(4*A*A-1) + (4*(A*Q+R)+h)"
    unfolding q_value by (simp_all add: algebra_simps)
qed

theorem binary_marked_wide_second_cut:
  fixes A B P R h Q :: int and Qbits Rbits :: "int list" and n :: nat
  assumes scale: "A = 2*B" and power: "A = 2^n"
    and positive: "0 < B" "0 < P" and prefix: "P < A"
    and r_digits: "set Rbits \<subseteq> {0,1}" and r_width: "length Rbits = n"
    and q_digits: "set Qbits \<subseteq> {0,1}" and q_width: "length Qbits = n"
    and r_source: "R = binary_coefficient_value (rev Rbits)"
    and h_source: "h = (if P<B then 0 else 1)"
    and q_source: "Q = 2*P-h*A" "Q = binary_coefficient_value (rev Qbits)"
  shows "h=0 \<or> h=1"
    "length (Qbits @ Rbits @ [0,h]) = 2*n+2"
    "set (Qbits @ Rbits @ [0,h]) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) < 4*A*A-1"
    "2*(4*A*P)+4*R = h*(4*A*A-1) +
      binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
proof -
  have rd: "set (rev Rbits) \<subseteq> {0,1}" using r_digits by simp
  note rb = binary_marked_digit_word_bound[OF rd]
  have rbound: "0 \<le> R" "R < A" using rb r_width r_source power by auto
  note normal = binary_marked_two_cut_normalization
    [OF scale positive prefix rbound h_source q_source(1)]
  have valuation: "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) = 4*(A*Q+R)+h"
    using binary_marked_second_word_value[of Qbits Rbits h]
    by (simp only: r_width power[symmetric] r_source q_source(2))
  show "h=0 \<or> h=1" by (rule normal(1))
  show "length (Qbits @ Rbits @ [0,h]) = 2*n+2" using q_width r_width by (simp only: length_append list.size; arith)
  show "set (Qbits @ Rbits @ [0,h]) \<subseteq> {0,1}"
    using q_digits r_digits normal(1) by auto
  show "0 < binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    by (simp only: valuation normal(10))
  show "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) < 4*A*A-1"
    by (simp only: valuation normal(11))
  show "2*(4*A*P)+4*R = h*(4*A*A-1) +
      binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    by (simp only: valuation normal(13))
qed

theorem binary_marked_original_second_cut:
  fixes A B P R h Q :: int and Qbits Rbits :: "int list" and n :: nat
  assumes scale: "A = 2*B" and power: "A = 2^n"
    and positive: "0 < B" "0 < P" and prefix: "P < A"
    and r_digits: "set Rbits \<subseteq> {0,1}" and r_width: "length Rbits = n"
    and q_digits: "set Qbits \<subseteq> {0,1}" and q_width: "length Qbits+1 = n"
    and r_source: "R = binary_coefficient_value (rev Rbits)"
    and h_source: "h = (if P<B then 0 else 1)"
    and q_source: "Q = 2*P-h*A" "Q = binary_coefficient_value (rev (Qbits @ [0]))"
  shows "h=0 \<or> h=1"
    "length (Qbits @ Rbits @ [0,h]) = 2*n+1"
    "set (Qbits @ Rbits @ [0,h]) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) < 2*A*A-1"
    "2*(2*A*P)+4*R = h*(2*A*A-1) +
      binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
proof -
  have rd: "set (rev Rbits) \<subseteq> {0,1}" using r_digits by simp
  note rb = binary_marked_digit_word_bound[OF rd]
  have rbound: "0 \<le> R" "R < A" using rb r_width r_source power by auto
  note normal = binary_marked_two_cut_normalization
    [OF scale positive prefix rbound h_source q_source(1)]
  have valuation: "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) = 2*A*Q+4*R+h"
    using binary_marked_original_second_word_value[of Qbits Rbits h]
    by (simp only: r_width power[symmetric] r_source q_source(2))
  show "h=0 \<or> h=1" by (rule normal(1))
  show "length (Qbits @ Rbits @ [0,h]) = 2*n+1" using q_width r_width by (simp only: length_append list.size; arith)
  show "set (Qbits @ Rbits @ [0,h]) \<subseteq> {0,1}"
    using q_digits r_digits normal(1) by auto
  show "0 < binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    by (simp only: valuation normal(8))
  show "binary_coefficient_value (rev (Qbits @ Rbits @ [0,h])) < 2*A*A-1"
    by (simp only: valuation normal(9))
  show "2*(2*A*P)+4*R = h*(2*A*A-1) +
      binary_coefficient_value (rev (Qbits @ Rbits @ [0,h]))"
    by (simp only: valuation normal(12))
qed

text \<open>The source prefix is a fixed-width MSD-first word. Its first
bit supplies the half-prefix phase; shifting the remaining bits supplies Q,
and reversing the entire prefix supplies R. No numerical Q/R proposal is
accepted independently of these source words.\<close>

lemma binary_marked_source_prefix_fields:
  fixes d A B P :: int and tail :: "int list"
  assumes digit: "d=0 \<or> d=1" and digits: "set tail \<subseteq> {0,1}"
    and a_source: "A = 2^(Suc (length tail))"
    and b_source: "B = 2^(length tail)"
    and p_source: "P = binary_coefficient_value (rev (d#tail))"
  shows "0 < B" "A = 2*B" "0 \<le> P" "P < A"
    "d = (if P<B then 0 else 1)"
    "2*P-d*A = binary_coefficient_value (rev (tail@[0]))"
proof -
  have bpos: "0 < B" unfolding b_source by simp
  have scale: "A = 2*B" unfolding a_source b_source by (simp add: power_Suc)
  have source_digits: "set (rev (d#tail)) \<subseteq> {0,1}"
    using digit digits by auto
  note bounds = binary_marked_digit_word_bound[OF source_digits]
  have p0: "0 \<le> P" and pbound: "P < A"
    using bounds p_source a_source by auto
  have tail_digits: "set (rev tail) \<subseteq> {0,1}" using digits by simp
  note tail_bounds = binary_marked_digit_word_bound[OF tail_digits]
  have tail0: "0 \<le> binary_coefficient_value (rev tail)"
    and tailbound: "binary_coefficient_value (rev tail) < B"
    using tail_bounds b_source by auto
  have expansion: "P = binary_coefficient_value (rev tail) + B*d"
    using p_source b_source by (simp add: rev_append binary_coefficient_append)
  have phase: "d = (if P<B then 0 else 1)"
  proof (cases "d=0")
    case True
    have "P<B" using True expansion tailbound by simp
    then show ?thesis using True by simp
  next
    case False
    have one: "d=1" using digit False by blast
    have "B \<le> P" using one expansion tail0 by simp
    then show ?thesis using one by simp
  qed
  have qword: "2*P-d*A = binary_coefficient_value (rev (tail@[0]))"
  proof -
    have "2*P-d*A = 2*(binary_coefficient_value (rev tail)+B*d)-d*(2*B)"
      by (simp only: expansion scale)
    also have "... = 2*binary_coefficient_value (rev tail)" by (simp add: algebra_simps)
    also have "... = binary_coefficient_value (rev (tail@[0]))" by simp
    finally show ?thesis .
  qed
  show "0 < B" by (rule bpos)
  show "A = 2*B" by (rule scale)
  show "0 \<le> P" by (rule p0)
  show "P < A" by (rule pbound)
  show "d = (if P<B then 0 else 1)" by (rule phase)
  show "2*P-d*A = binary_coefficient_value (rev (tail@[0]))" by (rule qword)
qed

theorem binary_marked_source_second_cuts:
  fixes d A B P R Q :: int and tail :: "int list"
  assumes digit: "d=0 \<or> d=1" and digits: "set tail \<subseteq> {0,1}"
    and proper: "0 < binary_coefficient_value (rev (d#tail))"
  defines "A \<equiv> 2^(Suc (length tail))"
    and "B \<equiv> 2^(length tail)"
    and "P \<equiv> binary_coefficient_value (rev (d#tail))"
    and "R \<equiv> binary_coefficient_value (d#tail)"
    and "Q \<equiv> 2*P-d*A"
  shows "d = (if P<B then 0 else 1)"
    "Q = binary_coefficient_value (rev (tail@[0]))"
    "length ((tail@[0]) @ rev (d#tail) @ [0,d]) = 2*Suc (length tail)+2"
    "set ((tail@[0]) @ rev (d#tail) @ [0,d]) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d]))"
    "binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d])) < 4*A*A-1"
    "2*(4*A*P)+4*R = d*(4*A*A-1) +
      binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d]))"
    "length (tail @ rev (d#tail) @ [0,d]) = 2*Suc (length tail)+1"
    "set (tail @ rev (d#tail) @ [0,d]) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d]))"
    "binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d])) < 2*A*A-1"
    "2*(2*A*P)+4*R = d*(2*A*A-1) +
      binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d]))"
proof -
  have apower: "A = 2^(Suc (length tail))" by (simp only: A_def)
  have bpower: "B = 2^(length tail)" by (simp only: B_def)
  have pvalue: "P = binary_coefficient_value (rev (d#tail))" by (simp only: P_def)
  note fields = binary_marked_source_prefix_fields[OF digit digits apower bpower pvalue]
  have ppos: "0 < P" using proper by (simp only: P_def)
  have rd: "set (rev (d#tail)) \<subseteq> {0,1}" using digit digits by auto
  have rw: "length (rev (d#tail)) = Suc (length tail)" by simp
  have qd: "set (tail@[0]) \<subseteq> {0,1}" using digits by simp
  have qw: "length (tail@[0]) = Suc (length tail)" by simp
  have rvalue: "R = binary_coefficient_value (rev (rev (d#tail)))" by (simp add: R_def)
  have qformula: "Q = 2*P-d*A" by (simp only: Q_def)
  have qvalue: "Q = binary_coefficient_value (rev (tail@[0]))"
    using fields(6) by (simp only: Q_def)
  note wide = binary_marked_wide_second_cut
    [where Qbits="tail@[0]" and Rbits="rev (d#tail)" and n="Suc (length tail)",
      OF fields(2) apower fields(1) ppos fields(4) rd rw qd qw rvalue fields(5) qformula qvalue]
  have oqw: "length tail+1 = Suc (length tail)" by simp
  note original = binary_marked_original_second_cut
    [where Qbits=tail and Rbits="rev (d#tail)" and n="Suc (length tail)",
      OF fields(2) apower fields(1) ppos fields(4) rd rw digits oqw rvalue fields(5) qformula qvalue]
  show "d = (if P<B then 0 else 1)" by (rule fields(5))
  show "Q = binary_coefficient_value (rev (tail@[0]))" by (rule qvalue)
  show "length ((tail@[0]) @ rev (d#tail) @ [0,d]) = 2*Suc (length tail)+2" by (rule wide(2))
  show "set ((tail@[0]) @ rev (d#tail) @ [0,d]) \<subseteq> {0,1}" by (rule wide(3))
  show "0 < binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d]))" by (rule wide(4))
  show "binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d])) < 4*A*A-1" by (rule wide(5))
  show "2*(4*A*P)+4*R = d*(4*A*A-1) +
      binary_coefficient_value (rev ((tail@[0]) @ rev (d#tail) @ [0,d]))" by (rule wide(6))
  show "length (tail @ rev (d#tail) @ [0,d]) = 2*Suc (length tail)+1" by (rule original(2))
  show "set (tail @ rev (d#tail) @ [0,d]) \<subseteq> {0,1}" by (rule original(3))
  show "0 < binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d]))" by (rule original(4))
  show "binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d])) < 2*A*A-1" by (rule original(5))
  show "2*(2*A*P)+4*R = d*(2*A*A-1) +
      binary_coefficient_value (rev (tail @ rev (d#tail) @ [0,d]))" by (rule original(6))
qed

text \<open>The reversed second numerators are derived from the same
source prefix as the forward cuts. The wide and original words remain
distinct; no externally supplied reversed numerator is used.\<close>

lemma binary_marked_source_second_reflection:
  fixes d A P :: int and tail :: "int list"
  assumes A_def: "A = 2^(Suc (length tail))"
    and P_def: "P = binary_coefficient_value (rev (d#tail))"
  shows "2*binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d]) =
      2*binary_coefficient_value tail + 2*A*P + 4*A*A*d"
    "2*binary_coefficient_value (tail @ rev (d#tail) @ [0,d]) =
      2*binary_coefficient_value tail + A*P + 2*A*A*d"
proof -
  let ?n = "Suc (length tail)"
  have qwidth: "length (tail@[0]) = ?n" by simp
  have rwidth: "length (rev (d#tail)) = ?n" by simp
  have oldwidth: "length tail+1 = ?n" by simp
  have qzero: "binary_coefficient_value (tail@[0]) = binary_coefficient_value tail"
    by (simp add: binary_coefficient_append)
  have rvalue: "binary_coefficient_value (rev (d#tail)) = P" by (simp only: P_def)
  have exponent_wide: "2*?n+1 = ?n+?n+1" by arith
  have exponent_old: "2*?n = ?n+?n" by arith
  have power_wide: "(2::int)^(2*?n+Suc 0) = 2*A*A"
    by (simp only: One_nat_def[symmetric] exponent_wide A_def power_add power_one; simp add: algebra_simps)
  have power_old: "(2::int)^(2*?n) = A*A"
    unfolding exponent_old A_def by (simp add: power_add algebra_simps)
  have scale: "2*(2::int)^(?n-1) = A" unfolding A_def by (simp add: power_Suc)
  have wide: "binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d]) =
      binary_coefficient_value tail + A*P + 2*A*A*d"
    using binary_marked_wide_second_reverse_value
      [where Q="tail@[0]" and R="rev (d#tail)" and n="?n" and m="Suc 0" and h=d,
        OF qwidth rwidth]
    by (simp only: replicate.simps append_Cons append_Nil qzero rvalue A_def[symmetric] power_wide One_nat_def)
  have original: "binary_coefficient_value (tail @ rev (d#tail) @ [0,d]) =
      binary_coefficient_value tail + 2^(?n-1)*P + A*A*d"
    using binary_marked_original_second_reverse_value
      [where Q=tail and R="rev (d#tail)" and n="?n" and h=d, OF oldwidth rwidth]
    by (simp only: rvalue power_old)
  show "2*binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d]) =
      2*binary_coefficient_value tail + 2*A*P + 4*A*A*d"
    by (simp only: wide; simp add: algebra_simps)
  show "2*binary_coefficient_value (tail @ rev (d#tail) @ [0,d]) =
      2*binary_coefficient_value tail + A*P + 2*A*A*d"
    by (simp only: original; simp add: A_def power_Suc algebra_simps)
qed

text \<open>The source prefix uses a half-open binary cell. Its first bit
therefore selects the scalar half boundary exactly, including equality on
the high side; mere convergence of approximants would not suffice there.\<close>

lemma binary_marked_source_half_branch:
  fixes d A B P :: int and tail :: "int list" and f :: real
  assumes digit: "d=0 \<or> d=1" and digits: "set tail \<subseteq> {0,1}"
    and a_source: "A = 2^(Suc (length tail))"
    and b_source: "B = 2^(length tail)"
    and p_source: "P = binary_coefficient_value (rev (d#tail))"
    and lower: "of_int P / of_int A \<le> f"
    and upper: "f < of_int (P+1) / of_int A"
  shows "d = (if f < 1/2 then 0 else 1)"
proof -
  note fields = binary_marked_source_prefix_fields[OF digit digits a_source b_source p_source]
  have bpos: "0 < (of_int B::real)" using fields(1) by simp
  have apos: "0 < (of_int A::real)" using fields(1,2) by simp
  have b_nonzero: "(of_int B::real) \<noteq> 0" using bpos by simp
  have cancelled: "((of_int B::real)*1)/(of_int B*2) = 1/2"
    by (rule nonzero_mult_divide_mult_cancel_left[OF b_nonzero])
  have half: "(of_int B::real)/of_int A = 1/2"
    using cancelled fields(2) by (simp add: mult.commute)
  have branch: "P<B \<longleftrightarrow> f<1/2"
  proof
    assume small: "P<B"
    have integer: "P+1 \<le> B" using small by arith
    have cast: "(of_int (P+1)::real) \<le> of_int B" using integer by simp
    have quotient: "(of_int (P+1)::real)/of_int A \<le> of_int B/of_int A"
      by (rule divide_right_mono[OF cast]) (use apos in auto)
    show "f<1/2" using upper quotient half by linarith
  next
    assume small: "f<1/2"
    show "P<B"
    proof (rule ccontr)
      assume "\<not> P<B"
      then have integer: "B \<le> P" by simp
      have cast: "(of_int B::real) \<le> of_int P" using integer by simp
      have quotient: "(of_int B::real)/of_int A \<le> of_int P/of_int A"
        by (rule divide_right_mono[OF cast]) (use apos in auto)
      show False using quotient lower small half by linarith
    qed
  qed
  show ?thesis using fields(5) branch by simp
qed

lemma binary_marked_prefix_cell_error:
  fixes B P f x :: real
  assumes positive: "0 < B"
    and source: "P/B \<le> f" "f \<le> (P+1)/B"
    and candidate: "P/B \<le> x" "x \<le> (P+1)/B"
  shows "\<bar>x-f\<bar> \<le> 1/B"
proof -
  have span: "(P+1)/B = P/B + 1/B"
    by (simp add: add_divide_distrib)
  show ?thesis using source candidate span by (simp only: abs_le_iff; linarith)
qed

lemma binary_marked_prefix_geometric_error:
  fixes f :: real and P x :: "nat \<Rightarrow> real"
  assumes source: "\<And>n. P n / 2^n \<le> f" "\<And>n. f \<le> (P n+1) / 2^n"
    and candidate: "\<And>n. P n / 2^n \<le> x n" "\<And>n. x n \<le> (P n+1) / 2^n"
  shows "\<bar>x n-f\<bar> \<le> (1/2::real)^n"
proof -
  have bound: "\<bar>x n-f\<bar> \<le> 1/(2::real)^n"
    by (rule binary_marked_prefix_cell_error[OF _ source(1) source(2) candidate(1) candidate(2)]) simp
  show ?thesis using bound by (simp add: power_divide)
qed

lemma binary_marked_prefix_residuals:
  fixes B P R :: real
  shows "B*(B*P+B-1-R)-P*(B^2-1) = B*(B-1-R)+P"
    "(P+1)*(B^2-1)-B*(B*P+B-1-R) = B*R+(B-1-P)"
    "B*(2*B*P)-P*(2*B^2-1) = P"
    "(P+1)*(2*B^2-1)-B*(2*B*P) = 2*B^2-(P+1)"
  by (simp_all add: power2_eq_square algebra_simps)

lemma binary_complement_reflected_numerator:
  fixes B P R :: real
  shows "(B-1-P)*B+R = (B^2-1)-(B*P+B-1-R)"
  by (simp add: power2_eq_square algebra_simps)

lemma binary_complement_period_ratios:
  fixes B P R :: real
  assumes denominator: "B^2-1 \<noteq> 0"
  shows "((B-1-P)*B+R)/(B^2-1) = 1-(B*P+B-1-R)/(B^2-1)"
proof -
  have numerator: "(B-1-P)*B+R = (B^2-1)-(B*P+B-1-R)"
    by (rule binary_complement_reflected_numerator)
  show ?thesis unfolding numerator
    by (subst diff_divide_distrib) (use denominator in simp)
qed

lemma binary_zero_padded_period_ratios:
  fixes B P R :: real
  assumes denominator: "2*B^2-1 \<noteq> 0"
  shows "(B*P+R)/(2*B^2-1) = ((2*B*P)/(2*B^2-1))/2 + R/(2*B^2-1)"
proof -
  have half: "(2*x/d)/2 = x/d" for x d :: real
    by (subst divide_divide_eq_left') (rule nonzero_mult_divide_mult_cancel_left, simp)
  show ?thesis by (simp only: add_divide_distrib mult.assoc half)
qed

text \<open>At tick zero both marked sources expose the same scalar. The
zero-padded first and second expressions are marked-source limits even when
f and r are zero; the scalar integer seed one has a different first step.\<close>

definition binary_periodic_marked_step :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "binary_periodic_marked_step width value reflected = value + 2^width * reflected"

lemma binary_complement_issued_steps:
  fixes f reflected_first reflected_second :: real
  assumes first: "reflected_first = 1-f" and second: "reflected_second = f"
  shows "binary_periodic_marked_step 1 (1+f) reflected_first = 3-f"
    "binary_periodic_marked_step 2 (3-f) reflected_second = 3*(1+f)"
  using first second by (simp_all add: binary_periodic_marked_step_def algebra_simps)

lemma binary_zero_padded_issued_steps:
  fixes f r reflected_second :: real
  assumes second: "reflected_second = f/2+r"
  shows "binary_periodic_marked_step 1 (1+f) r = 1+f+2*r"
    "binary_periodic_marked_step 1 (1+f+2*r) reflected_second = 1+2*f+4*r"
  using second by (simp_all add: binary_periodic_marked_step_def algebra_simps)

text \<open>The third reflected quantity is the value of the second source
word. The doubled form avoids division or rounding in the issued integer
certificate; it applies separately to the two different period lengths.\<close>

lemma binary_marked_source_third_numerators:
  fixes d A P :: int and tail :: "int list"
  assumes A_def: "A = 2^(Suc (length tail))"
    and P_def: "P = binary_coefficient_value (rev (d#tail))"
  shows "4*binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d]) =
      4*binary_coefficient_value tail + 4*A*P + 2*((4*A*A-1)+1)*d"
    "4*binary_coefficient_value (tail @ rev (d#tail) @ [0,d]) =
      4*binary_coefficient_value tail + 2*A*P + 2*((2*A*A-1)+1)*d"
proof -
  note issued = binary_marked_source_second_reflection[OF A_def P_def]
  show "4*binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d]) =
      4*binary_coefficient_value tail + 4*A*P + 2*((4*A*A-1)+1)*d"
    using issued(1) by (simp add: algebra_simps; linarith)
  show "4*binary_coefficient_value (tail @ rev (d#tail) @ [0,d]) =
      4*binary_coefficient_value tail + 2*A*P + 2*((2*A*A-1)+1)*d"
    using issued(2) by (simp add: algebra_simps; linarith)
qed

lemma binary_marked_third_from_issued_numerator:
  fixes W T N R D :: real and h :: int
  assumes phase: "h=0 \<or> h=1" and nonzero: "D \<noteq> 0"
    and issued: "4*W = 4*T+N+2*(D+1)*of_int h"
  shows "binary_periodic_marked_step (if h=0 then 1 else 2)
      (1+2*(N/D)+4*(R/D)) (W/D) =
    (if h=0 then 1+(5/2)*(N/D)+4*(R/D)+2*(T/D)
     else 3+3*(N/D)+4*(R/D)+4*(T/D)+2/D)"
proof (cases "h=0")
  case True
  then show ?thesis using issued nonzero
    by (simp add: binary_periodic_marked_step_def field_simps algebra_simps; linarith)
next
  case False
  have one: "h=1" using phase False by blast
  show ?thesis using issued nonzero one False
    by (simp add: binary_periodic_marked_step_def field_simps algebra_simps; linarith)
qed

theorem binary_marked_source_third_issued_formula:
  fixes d A P R T Wwide Wold :: int and tail :: "int list"
    and Dwide Dold Nwide Nold :: real
  assumes digit: "d=0 \<or> d=1"
    and A_def: "A = 2^(Suc (length tail))"
    and P_def: "P = binary_coefficient_value (rev (d#tail))"
    and R_def: "R = binary_coefficient_value (d#tail)"
    and T_def: "T = binary_coefficient_value tail"
    and Wwide_def: "Wwide = binary_coefficient_value ((tail@[0]) @ rev (d#tail) @ [0,d])"
    and Wold_def: "Wold = binary_coefficient_value (tail @ rev (d#tail) @ [0,d])"
    and Dwide_def: "Dwide = of_int (4*A*A-1)" and Dold_def: "Dold = of_int (2*A*A-1)"
    and Nwide_def: "Nwide = of_int (4*A*P)" and Nold_def: "Nold = of_int (2*A*P)"
  shows "binary_periodic_marked_step (if d=0 then 1 else 2)
      (1+2*(Nwide/Dwide)+4*(of_int R/Dwide)) (of_int Wwide/Dwide) =
    (if d=0 then 1+(5/2)*(Nwide/Dwide)+4*(of_int R/Dwide)+2*(of_int T/Dwide)
     else 3+3*(Nwide/Dwide)+4*(of_int R/Dwide)+4*(of_int T/Dwide)+2/Dwide)"
    "binary_periodic_marked_step (if d=0 then 1 else 2)
      (1+2*(Nold/Dold)+4*(of_int R/Dold)) (of_int Wold/Dold) =
    (if d=0 then 1+(5/2)*(Nold/Dold)+4*(of_int R/Dold)+2*(of_int T/Dold)
     else 3+3*(Nold/Dold)+4*(of_int R/Dold)+4*(of_int T/Dold)+2/Dold)"
proof -
  note issued = binary_marked_source_third_numerators[OF A_def P_def]
  have apos: "0 < A" unfolding A_def by simp
  have square: "0 < A*A" by (rule mult_pos_pos[OF apos apos])
  have wdenom: "4*A*A-1 \<noteq> 0" using square by (simp only: mult.assoc; linarith)
  have odenom: "2*A*A-1 \<noteq> 0" using square by (simp only: mult.assoc; linarith)
  have cast_nonzero: "(of_int z::real) \<noteq> 0" if "z \<noteq> 0" for z :: int
    using that by simp
  have wide_nonzero: "Dwide \<noteq> 0"
    unfolding Dwide_def by (rule cast_nonzero[OF wdenom])
  have old_nonzero: "Dold \<noteq> 0"
    unfolding Dold_def by (rule cast_nonzero[OF odenom])
  have cast_issue: "4*(of_int w::real) = 4*of_int t+of_int num+2*(of_int den+1)*of_int h"
    if "4*w = 4*t+num+2*(den+1)*h" for w t num den h :: int
    using arg_cong[OF that, where f="of_int :: int \<Rightarrow> real"] by simp
  have wide_numerator: "4*of_int Wwide = 4*of_int T+Nwide+2*(Dwide+1)*of_int d"
    unfolding Wwide_def T_def Nwide_def Dwide_def by (rule cast_issue[OF issued(1)])
  have old_numerator: "4*of_int Wold = 4*of_int T+Nold+2*(Dold+1)*of_int d"
    unfolding Wold_def T_def Nold_def Dold_def by (rule cast_issue[OF issued(2)])
  show "binary_periodic_marked_step (if d=0 then 1 else 2)
      (1+2*(Nwide/Dwide)+4*(of_int R/Dwide)) (of_int Wwide/Dwide) =
    (if d=0 then 1+(5/2)*(Nwide/Dwide)+4*(of_int R/Dwide)+2*(of_int T/Dwide)
     else 3+3*(Nwide/Dwide)+4*(of_int R/Dwide)+4*(of_int T/Dwide)+2/Dwide)"
    by (rule binary_marked_third_from_issued_numerator[OF digit wide_nonzero wide_numerator])
  show "binary_periodic_marked_step (if d=0 then 1 else 2)
      (1+2*(Nold/Dold)+4*(of_int R/Dold)) (of_int Wold/Dold) =
    (if d=0 then 1+(5/2)*(Nold/Dold)+4*(of_int R/Dold)+2*(of_int T/Dold)
     else 3+3*(Nold/Dold)+4*(of_int R/Dold)+4*(of_int T/Dold)+2/Dold)"
    by (rule binary_marked_third_from_issued_numerator[OF digit old_nonzero old_numerator])
qed

lemma binary_marked_third_branch_limits:
  fixes f :: real and fraction backward suffix inverse_denominator :: "nat \<Rightarrow> real"
  assumes fraction: "(fraction \<longlongrightarrow> f) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
    and suffix: "(suffix \<longlongrightarrow> 0) sequentially"
    and inverse: "(inverse_denominator \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 1+(5/2)*fraction n+4*backward n+2*suffix n)
      \<longlongrightarrow> (5*(1+f)-3)/2) sequentially"
    "((\<lambda>n. 3+3*fraction n+4*backward n+4*suffix n+2*inverse_denominator n)
      \<longlongrightarrow> 3*(1+f)) sequentially"
proof -
  have low: "((\<lambda>n. 1+(5/2)*fraction n+4*backward n+2*suffix n)
      \<longlongrightarrow> 1+(5/2)*f+4*0+2*0) sequentially"
    by (intro tendsto_intros fraction backward suffix)
  have high: "((\<lambda>n. 3+3*fraction n+4*backward n+4*suffix n+2*inverse_denominator n)
      \<longlongrightarrow> 3+3*f+4*0+4*0+2*0) sequentially"
    by (intro tendsto_intros fraction backward suffix inverse)
  have low_endpoint: "1+(5/2)*f = (5*(1+f)-3)/2"
    by (simp add: field_simps algebra_simps)
  show "((\<lambda>n. 1+(5/2)*fraction n+4*backward n+2*suffix n)
      \<longlongrightarrow> (5*(1+f)-3)/2) sequentially"
    using low by (simp only: low_endpoint[symmetric] mult_zero_right add_0_right)
  show "((\<lambda>n. 3+3*fraction n+4*backward n+4*suffix n+2*inverse_denominator n)
      \<longlongrightarrow> 3*(1+f)) sequentially"
    using high by (simp add: algebra_simps)
qed

text \<open>The numerator premise is the checked source-word equation above.
The phase premise can be discharged from the half-open source prefix cell by
binary_marked_source_half_branch, including f=1/2. The four convergence
premises concern the actual normalized source components.\<close>

theorem binary_marked_third_issued_limit:
  fixes f :: real and phase :: "nat \<Rightarrow> int"
    and W T N R D :: "nat \<Rightarrow> real"
  assumes phase: "\<And>n. phase n = (if f<1/2 then 0 else 1)"
    and nonzero: "\<And>n. D n \<noteq> 0"
    and issued: "\<And>n. 4*W n = 4*T n+N n+2*(D n+1)*of_int (phase n)"
    and fraction: "((\<lambda>n. N n/D n) \<longlongrightarrow> f) sequentially"
    and backward: "((\<lambda>n. R n/D n) \<longlongrightarrow> 0) sequentially"
    and suffix: "((\<lambda>n. T n/D n) \<longlongrightarrow> 0) sequentially"
    and inverse: "((\<lambda>n. 1/D n) \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. binary_periodic_marked_step (if phase n=0 then 1 else 2)
      (1+2*(N n/D n)+4*(R n/D n)) (W n/D n)) \<longlongrightarrow>
    (if f<1/2 then (5*(1+f)-3)/2 else 3*(1+f))) sequentially"
proof (cases "f<1/2")
  case True
  have pointwise: "binary_periodic_marked_step (if phase n=0 then 1 else 2)
      (1+2*(N n/D n)+4*(R n/D n)) (W n/D n) =
      1+(5/2)*(N n/D n)+4*(R n/D n)+2*(T n/D n)" for n
  proof -
    have zero: "phase n = 0" using phase[of n] True by simp
    have valid: "phase n=0 \<or> phase n=1" using zero by simp
    show ?thesis using binary_marked_third_from_issued_numerator
      [OF valid nonzero[of n] issued[of n], where R="R n"] zero by simp
  qed
  have limit: "((\<lambda>n. 1+(5/2)*(N n/D n)+4*(R n/D n)+2*(T n/D n))
      \<longlongrightarrow> (5*(1+f)-3)/2) sequentially"
    by (rule binary_marked_third_branch_limits(1)[OF fraction backward suffix inverse])
  show ?thesis using limit True by (simp only: pointwise if_True)
next
  case False
  have pointwise: "binary_periodic_marked_step (if phase n=0 then 1 else 2)
      (1+2*(N n/D n)+4*(R n/D n)) (W n/D n) =
      3+3*(N n/D n)+4*(R n/D n)+4*(T n/D n)+2/D n" for n
  proof -
    have one: "phase n = 1" using phase[of n] False by simp
    have valid: "phase n=0 \<or> phase n=1" using one by simp
    show ?thesis using binary_marked_third_from_issued_numerator
      [OF valid nonzero[of n] issued[of n], where R="R n"] one by simp
  qed
  have limit: "((\<lambda>n. 3+3*(N n/D n)+4*(R n/D n)+4*(T n/D n)+2/D n)
      \<longlongrightarrow> 3*(1+f)) sequentially"
    using binary_marked_third_branch_limits(2)[OF fraction backward suffix inverse]
    by (simp only: times_divide_eq_right mult_1_right)
  show ?thesis using limit False by (simp only: pointwise if_False)
qed

lemma binary_marked_zero_is_not_scalar_step:
  "(1::real)+0+2*0 = 1" "(1::nat)+1 = 2" "(1::real) \<noteq> 2"
  by simp_all

text \<open>The following limit laws do not assume the irrational scalar
operation is defined. Convergence of the authenticated finite source and of
its reflected zero-padded suffix remains an input to this generic theorem.\<close>

theorem binary_marked_limit_laws:
  fixes f :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> f) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
proof -
  have first: "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f+2*0) sequentially"
    by (intro tendsto_intros prefix backward)
  have second: "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f+4*0) sequentially"
    by (intro tendsto_intros prefix backward)
  show "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    by (intro tendsto_intros prefix)+
  show "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
    using first second by simp_all
qed

lemma binary_geometric_error_converges:
  fixes X :: "nat \<Rightarrow> real" and L :: real
  assumes bound: "\<And>n. \<bar>X n-L\<bar> \<le> (1/2::real)^n"
  shows "(X \<longlongrightarrow> L) sequentially"
proof -
  have decay: "((\<lambda>n. (1/2::real)^n) \<longlongrightarrow> 0) sequentially"
    by (rule LIMSEQ_power_zero) simp
  show ?thesis
  proof (rule LIMSEQ_I)
    fix r :: real
    assume positive: "0 < r"
    obtain N where small: "\<forall>n\<ge>N. norm ((1/2::real)^n-0) < r"
      using LIMSEQ_D[OF decay positive] by blast
    have "\<forall>n\<ge>N. norm (X n-L) < r"
      using bound small by (auto simp: real_norm_def intro: le_less_trans)
    then show "\<exists>N. \<forall>n\<ge>N. norm (X n-L) < r" by blast
  qed
qed

lemma binary_marked_source_reverse_bounds:
  fixes d A :: int and tail :: "int list"
  assumes digit: "d=0 \<or> d=1" and digits: "set tail \<subseteq> {0,1}"
    and scale: "A = 2^(Suc (length tail))"
  shows "0 \<le> binary_coefficient_value (d#tail)"
    "binary_coefficient_value (d#tail) < A"
    "0 \<le> binary_coefficient_value tail"
    "binary_coefficient_value tail < A"
proof -
  have whole: "set (d#tail) \<subseteq> {0,1}" using digit digits by auto
  note w = binary_marked_digit_word_bound[OF whole]
  note t = binary_marked_digit_word_bound[OF digits]
  have power_nonnegative: "0 \<le> (2::int)^length tail" by simp
  have scales: "(2::int)^length tail \<le> A"
    using power_nonnegative scale by (simp only: power_Suc; linarith)
  show "0 \<le> binary_coefficient_value (d#tail)"
    "binary_coefficient_value (d#tail) < A" using w scale by auto
  show "0 \<le> binary_coefficient_value tail" using t by blast
  show "binary_coefficient_value tail < A" using t scales by linarith
qed

theorem binary_marked_limits_from_errors:
  fixes f :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix_error: "\<And>n. \<bar>prefix n-f\<bar> \<le> (1/2::real)^n"
    and backward_error: "\<And>n. \<bar>backward n\<bar> \<le> (1/2::real)^n"
  shows "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
proof -
  have prefix: "(prefix \<longlongrightarrow> f) sequentially"
    by (rule binary_geometric_error_converges[OF prefix_error])
  have backward: "(backward \<longlongrightarrow> 0) sequentially"
    by (rule binary_geometric_error_converges[where L=0]) (use backward_error in simp)
  show "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
    using binary_marked_limit_laws[OF prefix backward] by blast+
qed

lemma binary_affine_endpoint_limits:
  fixes x :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> x-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-x) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*x) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> x) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 2*x-1) sequentially"
  using binary_marked_limit_laws[OF prefix backward] by (simp_all add: algebra_simps)

corollary binary_sqrt2_marked_limits:
  fixes prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> sqrt 2-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-sqrt 2) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*sqrt 2) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> sqrt 2) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 2*sqrt 2-1) sequentially"
  by (rule binary_affine_endpoint_limits[OF prefix backward])+

corollary binary_golden_marked_limits:
  fixes prefix backward :: "nat \<Rightarrow> real" and phi :: real
  defines "phi \<equiv> (1+sqrt 5)/2"
  assumes prefix: "(prefix \<longlongrightarrow> phi-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-phi) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*phi) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> phi) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> sqrt 5) sequentially"
proof -
  have twice: "2*(x/2) = x" for x :: real
  proof -
    have unit: "x/1 = x" by simp
    have "(2*x)/(2*1) = x/1" by (rule nonzero_mult_divide_mult_cancel_left) simp
    then show ?thesis by (simp only: times_divide_eq_right mult_1_right unit)
  qed
  have endpoint: "2*phi-1 = sqrt 5" unfolding phi_def by (subst twice) simp
  note limits = binary_affine_endpoint_limits[OF prefix backward]
  show "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-phi) sequentially" by (rule limits(1))
  show "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*phi) sequentially" by (rule limits(2))
  show "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> phi) sequentially" by (rule limits(3))
  show "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> sqrt 5) sequentially"
    using limits(4) unfolding endpoint .
qed

ML \<open>
  val checked = @{thms binary_repeated_word_reversal binary_marked_repeat_cross_product
    binary_marked_repeat_reflected_cross_product binary_marked_repeat_reflected_ratio
    binary_marked_nonempty_repeated_period binary_marked_checked_period_reduction
    binary_marked_half_prefix_phase binary_marked_half_prefix_equal binary_marked_zero_word_value
    binary_marked_wide_second_reverse_value binary_marked_original_second_reverse_value
    binary_marked_second_reflected_words binary_marked_digit_word_bound
    binary_marked_second_word_value binary_marked_original_second_word_value
    binary_marked_integer_half_phase binary_marked_integer_half_quotient
    binary_marked_two_cut_normalization
    binary_marked_wide_second_cut binary_marked_original_second_cut
    binary_marked_source_prefix_fields binary_marked_source_second_cuts
    binary_marked_source_second_reflection binary_marked_source_half_branch
    binary_marked_prefix_cell_error
    binary_marked_prefix_geometric_error binary_marked_prefix_residuals
    binary_complement_reflected_numerator binary_complement_period_ratios
    binary_zero_padded_period_ratios binary_periodic_marked_step_def
    binary_complement_issued_steps binary_zero_padded_issued_steps
    binary_marked_source_third_numerators binary_marked_third_from_issued_numerator
    binary_marked_source_third_issued_formula
    binary_marked_third_branch_limits binary_marked_third_issued_limit
    binary_marked_zero_is_not_scalar_step binary_marked_limit_laws
    binary_geometric_error_converges binary_marked_source_reverse_bounds
    binary_marked_limits_from_errors
    binary_sqrt2_marked_limits binary_golden_marked_limits};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted binary marked period limits";
\<close>
end
