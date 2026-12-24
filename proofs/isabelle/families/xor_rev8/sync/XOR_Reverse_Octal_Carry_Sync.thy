theory XOR_Reverse_Octal_Carry_Sync
  imports Complex_Main
begin

unbundle bit_operations_syntax

text \<open>Two multiplication carries reading the same ordered high tail.
These facts do not yet connect an irrational source, a two-sheet issuer,
or the executable fixed-marker band to this abstract stream.\<close>

definition octal_carry_step :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_carry_step m d c = (m*d+c) div 8"

definition octal_product_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_product_digit m d c = (m*d+c) mod 8"

fun octal_carry_run :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_carry_run m ds c 0 = c"
| "octal_carry_run m ds c (Suc n) =
     octal_carry_step m (ds n) (octal_carry_run m ds c n)"

text \<open>Finite transition inventory for an all-seven product tail.  It is a
local lemma only: converting an infinite all-seven suffix into eventual
periodicity of the original source remains a separate obligation.\<close>

lemma octal_product2_seven_cases:
  assumes "d < 8" "c < 2" "octal_product_digit 2 d c = 7"
  shows "(c = 1 \<and> d = 3 \<and> octal_carry_step 2 d c = 0) \<or>
    (c = 1 \<and> d = 7 \<and> octal_carry_step 2 d c = 1)"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have c_cases: "c = 0 \<or> c = 1" using assms(2) by presburger
  show ?thesis using assms d_cases c_cases
    by (auto simp: octal_carry_step_def octal_product_digit_def)
qed

lemma octal_product3_seven_cases:
  assumes "d < 8" "c < 3" "octal_product_digit 3 d c = 7"
  shows "(c = 0 \<and> d = 5 \<and> octal_carry_step 3 d c = 1) \<or>
    (c = 1 \<and> d = 2 \<and> octal_carry_step 3 d c = 0) \<or>
    (c = 2 \<and> d = 7 \<and> octal_carry_step 3 d c = 2)"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have c_cases: "c = 0 \<or> c = 1 \<or> c = 2" using assms(2) by presburger
  show ?thesis using assms d_cases c_cases
    by (auto simp: octal_carry_step_def octal_product_digit_def)
qed

lemma octal_carry2_one_step_sync:
  assumes "d < 8" "a < 2" "b < 2"
  shows "octal_carry_step 2 d a = octal_carry_step 2 d b"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have a_cases: "a = 0 \<or> a = 1" using assms(2) by presburger
  have b_cases: "b = 0 \<or> b = 1" using assms(3) by presburger
  show ?thesis using assms d_cases a_cases b_cases
    by (auto simp: octal_carry_step_def)
qed

lemma octal_carry2_range:
  assumes "d < 8" "c < 2"
  shows "octal_carry_step 2 d c < 2"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have c_cases: "c = 0 \<or> c = 1" using assms(2) by presburger
  show ?thesis using assms d_cases c_cases
    by (auto simp: octal_carry_step_def)
qed

lemma octal_carry3_range:
  assumes "d < 8" "c < 3"
  shows "octal_carry_step 3 d c < 3"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have c_cases: "c = 0 \<or> c = 1 \<or> c = 2" using assms(2) by presburger
  show ?thesis using assms d_cases c_cases
    by (auto simp: octal_carry_step_def)
qed

lemma octal_carry3_order_and_gap:
  assumes "d < 8" "a < b" "b < 3"
  shows "octal_carry_step 3 d a \<le> octal_carry_step 3 d b \<and>
    octal_carry_step 3 d b \<le> Suc (octal_carry_step 3 d a)"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have a_cases: "a = 0 \<or> a = 1 \<or> a = 2" using assms(2,3) by presburger
  have b_cases: "b = 0 \<or> b = 1 \<or> b = 2" using assms(3) by presburger
  show ?thesis using assms d_cases a_cases b_cases
    by (auto simp: octal_carry_step_def)
qed

lemma octal_carry3_adjacent_exception:
  assumes "d < 8" "a < 2"
    "octal_carry_step 3 d a \<noteq> octal_carry_step 3 d (Suc a)"
  shows "(a = 0 \<and> d = 5 \<and> octal_carry_step 3 d a = 1) \<or>
    (a = 1 \<and> d = 2 \<and> octal_carry_step 3 d a = 0)"
proof -
  have d_cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7" using assms(1) by presburger
  have a_cases: "a = 0 \<or> a = 1" using assms(2) by presburger
  show ?thesis using assms d_cases a_cases
    by (auto simp: octal_carry_step_def)
qed

lemma octal_product3_seven_tail_period_two:
  assumes digits: "\<And>n. ds n < 8" and initial: "c < 3"
    and seven: "\<And>n. N \<le> n \<Longrightarrow>
      octal_product_digit 3 (ds n) (octal_carry_run 3 ds c n) = 7"
  shows "\<And>n. N \<le> n \<Longrightarrow> ds (n+2) = ds n"
proof -
  have carry: "octal_carry_run 3 ds c n < 3" for n
    by (induction n) (use initial digits octal_carry3_range in auto)
  fix n assume lower: "N \<le> n"
  have a: "(octal_carry_run 3 ds c n = 0 \<and> ds n = 5 \<and>
      octal_carry_run 3 ds c (Suc n) = 1) \<or>
    (octal_carry_run 3 ds c n = 1 \<and> ds n = 2 \<and>
      octal_carry_run 3 ds c (Suc n) = 0) \<or>
    (octal_carry_run 3 ds c n = 2 \<and> ds n = 7 \<and>
      octal_carry_run 3 ds c (Suc n) = 2)"
    using octal_product3_seven_cases[OF digits carry seven[OF lower]] by simp
  have b: "(octal_carry_run 3 ds c (Suc n) = 0 \<and> ds (Suc n) = 5 \<and>
      octal_carry_run 3 ds c (Suc (Suc n)) = 1) \<or>
    (octal_carry_run 3 ds c (Suc n) = 1 \<and> ds (Suc n) = 2 \<and>
      octal_carry_run 3 ds c (Suc (Suc n)) = 0) \<or>
    (octal_carry_run 3 ds c (Suc n) = 2 \<and> ds (Suc n) = 7 \<and>
      octal_carry_run 3 ds c (Suc (Suc n)) = 2)"
    using octal_product3_seven_cases[OF digits carry seven[of "Suc n"]] lower by simp
  have z: "octal_product_digit 3 (ds (Suc (Suc n)))
      (octal_carry_run 3 ds c (Suc (Suc n))) = 7"
    by (rule seven) (use lower in simp)
  from octal_product3_seven_cases[OF digits carry z] a b
  show "ds (n+2) = ds n" by auto
qed

lemma octal_product2_seven_tail_period_two:
  assumes digits: "\<And>n. ds n < 8" and initial: "c < 2"
    and seven: "\<And>n. N \<le> n \<Longrightarrow>
      octal_product_digit 2 (ds n) (octal_carry_run 2 ds c n) = 7"
  shows "\<And>n. N \<le> n \<Longrightarrow> ds (n+2) = ds n"
proof -
  have carry: "octal_carry_run 2 ds c n < 2" for n
    by (induction n) (use initial digits octal_carry2_range in auto)
  have tail_seven: "N \<le> i \<Longrightarrow> ds i = 7" for i
  proof -
    assume lower: "N \<le> i"
    have next_carry: "octal_carry_run 2 ds c (Suc i) = 1"
      using octal_product2_seven_cases[OF digits carry seven[of "Suc i"]] lower by auto
    show "ds i = 7"
      using octal_product2_seven_cases[OF digits carry seven[OF lower]] next_carry by auto
  qed
  fix n assume lower: "N \<le> n"
  have later: "N \<le> n+2" using lower by simp
  show "ds (n+2) = ds n" using tail_seven[OF lower] tail_seven[OF later] by simp
qed

lemma octal_carry_equal_forever:
  assumes same: "octal_carry_run m ds a n = octal_carry_run m ds b n"
    and later: "n \<le> k"
  shows "octal_carry_run m ds a k = octal_carry_run m ds b k"
proof -
  obtain r where "k = n + r" using later by (auto simp: le_iff_add)
  have same_later: "octal_carry_run m ds a (n+r) = octal_carry_run m ds b (n+r)"
    using same by (induction r) simp_all
  then show ?thesis using \<open>k = n + r\<close> by simp
qed

lemma octal_carry3_ordered_runs:
  assumes digits: "\<And>n. ds n < 8" and initial: "a \<le> b" "b < 3"
  shows "octal_carry_run 3 ds a n \<le> octal_carry_run 3 ds b n \<and>
    octal_carry_run 3 ds b n < 3"
proof (induction n)
  case 0
  then show ?case using initial by simp
next
  case (Suc n)
  let ?a = "octal_carry_run 3 ds a n"
  let ?b = "octal_carry_run 3 ds b n"
  have bounds: "?a \<le> ?b" "?b < 3" using Suc.IH by auto
  have range: "octal_carry_step 3 (ds n) ?b < 3"
    by (rule octal_carry3_range[OF digits bounds(2)])
  show ?case
  proof (cases "?a = ?b")
    case True
    then show ?thesis using range by simp
  next
    case False
    have "?a < ?b" using bounds False by simp
    from octal_carry3_order_and_gap[OF digits this bounds(2)] range
    show ?thesis by simp
  qed
qed

lemma octal_adjacent_nat:
  fixes x y :: nat
  assumes "x \<le> y" "y \<le> Suc x" "x \<noteq> y"
  shows "y = Suc x"
  using assms by presburger

lemma octal_carry3_persistent_pair_is_period_two:
  assumes digits: "\<And>n. ds n < 8" and initial: "a \<le> b" "b < 3"
    and distinct: "\<And>n. octal_carry_run 3 ds a n \<noteq> octal_carry_run 3 ds b n"
  shows "\<forall>n\<ge>1. ds (n+2) = ds n \<and> (ds n = 5 \<or> ds n = 2)"
proof -
  have adjacent: "octal_carry_run 3 ds b (Suc n) = Suc (octal_carry_run 3 ds a (Suc n))" for n
  proof -
    have ordered: "octal_carry_run 3 ds a n < octal_carry_run 3 ds b n"
      using octal_carry3_ordered_runs[where ds=ds and a=a and b=b and n=n, OF digits initial]
        distinct[of n] by auto
    have bound: "octal_carry_run 3 ds b n < 3"
      using octal_carry3_ordered_runs[where ds=ds and a=a and b=b and n=n, OF digits initial] by auto
    have gap: "octal_carry_step 3 (ds n) (octal_carry_run 3 ds a n) \<le>
        octal_carry_step 3 (ds n) (octal_carry_run 3 ds b n) \<and>
      octal_carry_step 3 (ds n) (octal_carry_run 3 ds b n) \<le>
        Suc (octal_carry_step 3 (ds n) (octal_carry_run 3 ds a n))"
      by (rule octal_carry3_order_and_gap[where d="ds n", OF digits[of n] ordered bound])
    have separated: "octal_carry_step 3 (ds n) (octal_carry_run 3 ds a n) \<noteq>
        octal_carry_step 3 (ds n) (octal_carry_run 3 ds b n)"
      using distinct[of "Suc n"] by (simp only: octal_carry_run.simps; simp)
    have steps: "octal_carry_step 3 (ds n) (octal_carry_run 3 ds b n) =
        Suc (octal_carry_step 3 (ds n) (octal_carry_run 3 ds a n))"
      by (rule octal_adjacent_nat[OF gap[THEN conjunct1] gap[THEN conjunct2] separated])
    show ?thesis using steps by (simp only: octal_carry_run.simps; simp)
  qed
  have exceptional:
    "(octal_carry_run 3 ds a (Suc n) = 0 \<and> ds (Suc n) = 5 \<and>
      octal_carry_run 3 ds a (Suc (Suc n)) = 1) \<or>
     (octal_carry_run 3 ds a (Suc n) = 1 \<and> ds (Suc n) = 2 \<and>
      octal_carry_run 3 ds a (Suc (Suc n)) = 0)" for n
  proof -
    have upper: "octal_carry_run 3 ds b (Suc n) < 3"
      using octal_carry3_ordered_runs[where ds=ds and a=a and b=b and n="Suc n", OF digits initial] by auto
    have lower: "octal_carry_run 3 ds a (Suc n) < 2" using upper adjacent[of n] by simp
    have next_a: "octal_carry_run 3 ds a (Suc (Suc n)) =
        octal_carry_step 3 (ds (Suc n)) (octal_carry_run 3 ds a (Suc n))"
      by (subst octal_carry_run.simps(2), rule refl)
    have next_b: "octal_carry_run 3 ds b (Suc (Suc n)) =
        octal_carry_step 3 (ds (Suc n)) (octal_carry_run 3 ds b (Suc n))"
      by (subst octal_carry_run.simps(2), rule refl)
    have separated: "octal_carry_step 3 (ds (Suc n)) (octal_carry_run 3 ds a (Suc n)) \<noteq>
        octal_carry_step 3 (ds (Suc n)) (Suc (octal_carry_run 3 ds a (Suc n)))"
      using distinct[of "Suc (Suc n)"] by (simp only: next_a next_b adjacent[of n]; simp)
    from octal_carry3_adjacent_exception[where d="ds (Suc n)",
        OF digits[of "Suc n"] lower separated]
    show ?thesis by simp
  qed
  show ?thesis
  proof (intro allI impI conjI)
    fix n :: nat
    assume "1 \<le> n"
    then obtain k :: nat where index_eq: "n = Suc k" by (cases n) auto
    show "ds (n+2) = ds n" using exceptional[of k] exceptional[of "Suc k"]
        exceptional[of "Suc (Suc k)"] unfolding index_eq by auto
    have digit_cases: "ds (Suc k) = 5 \<or> ds (Suc k) = 2"
      using exceptional[of k] by auto
    show "ds n = 5 \<or> ds n = 2" using digit_cases index_eq by simp
  qed
qed

lemma octal_carry3_nonperiodic_eventual_sync:
  assumes digits: "\<And>n. ds n < 8" and initial: "a \<le> b" "b < 3"
    and nonperiodic: "\<not> (\<exists>N. \<forall>n\<ge>N. ds (n+2) = ds n)"
  shows "\<exists>N. \<forall>n\<ge>N. octal_carry_run 3 ds a n = octal_carry_run 3 ds b n"
proof (rule ccontr)
  assume "\<not> (\<exists>N. \<forall>n\<ge>N. octal_carry_run 3 ds a n = octal_carry_run 3 ds b n)"
  then have distinct: "octal_carry_run 3 ds a n \<noteq> octal_carry_run 3 ds b n" for n
    using octal_carry_equal_forever by blast
  have "\<forall>n\<ge>1. ds (n+2) = ds n \<and> (ds n = 5 \<or> ds n = 2)"
    by (rule octal_carry3_persistent_pair_is_period_two[where ds=ds and a=a and b=b,
          OF digits initial distinct])
  then show False using nonperiodic by blast
qed

lemma octal_carry2_eventual_sync:
  assumes "ds 0 < 8" "a < 2" "b < 2"
  shows "\<forall>n\<ge>1. octal_carry_run 2 ds a n = octal_carry_run 2 ds b n"
proof -
  have step: "octal_carry_step 2 (ds 0) a = octal_carry_step 2 (ds 0) b"
    by (rule octal_carry2_one_step_sync[where d="ds 0" and a=a and b=b, OF assms])
  have first: "octal_carry_run 2 ds a 1 = octal_carry_run 2 ds b 1"
    using step by simp
  show ?thesis
  proof (intro allI impI)
    fix k :: nat
    assume later: "1 \<le> k"
    show "octal_carry_run 2 ds a k = octal_carry_run 2 ds b k"
      by (rule octal_carry_equal_forever[where m=2 and ds=ds and a=a and b=b and n=1 and k=k,
            OF first later])
  qed
qed

lemma octal_matched_product_xor_zero:
  assumes "a = b"
  shows "octal_product_digit m d a XOR octal_product_digit m d b = 0"
  using assms by simp

lemma octal_sync_yields_zero_high_tail:
  assumes "\<exists>N. \<forall>n\<ge>N. octal_carry_run m ds a n = octal_carry_run m ds b n"
  shows "\<exists>N. \<forall>n\<ge>N. octal_product_digit m (ds n) (octal_carry_run m ds a n)
    XOR octal_product_digit m (ds n) (octal_carry_run m ds b n) = 0"
  using assms octal_matched_product_xor_zero by blast


theorem octal_xor3_irrational_high_zero_conditional:
  fixes x :: real
  assumes irrational: "x \<notin> \<rat>"
    and period_implies_rational: "(\<exists>N. \<forall>n\<ge>N. ds (n+2) = ds n) \<Longrightarrow> x \<in> \<rat>"
    and digits: "\<And>n. ds n < 8" and initial: "a \<le> b" "b < 3"
  shows "\<exists>N. \<forall>n\<ge>N. octal_product_digit 3 (ds n) (octal_carry_run 3 ds a n)
    XOR octal_product_digit 3 (ds n) (octal_carry_run 3 ds b n) = 0"
proof -
  have nonperiodic: "\<not> (\<exists>N. \<forall>n\<ge>N. ds (n+2) = ds n)"
    using irrational period_implies_rational by blast
  have sync: "\<exists>N. \<forall>n\<ge>N. octal_carry_run 3 ds a n = octal_carry_run 3 ds b n"
    by (rule octal_carry3_nonperiodic_eventual_sync[where ds=ds and a=a and b=b,
          OF digits initial nonperiodic])
  show ?thesis by (rule octal_sync_yields_zero_high_tail[OF sync])
qed

theorem octal_xor2_bounded_high_zero:
  assumes "ds 0 < 8" "a < 2" "b < 2"
  shows "\<forall>n\<ge>1. octal_product_digit 2 (ds n) (octal_carry_run 2 ds a n)
    XOR octal_product_digit 2 (ds n) (octal_carry_run 2 ds b n) = 0"
proof -
  have sync: "\<forall>n\<ge>1. octal_carry_run 2 ds a n = octal_carry_run 2 ds b n"
    by (rule octal_carry2_eventual_sync[where ds=ds and a=a and b=b, OF assms])
  show ?thesis
  proof (intro allI impI)
    fix k :: nat
    assume later: "1 \<le> k"
    have same: "octal_carry_run 2 ds a k = octal_carry_run 2 ds b k"
      by (rule sync[rule_format, OF later])
    show "octal_product_digit 2 (ds k) (octal_carry_run 2 ds a k)
      XOR octal_product_digit 2 (ds k) (octal_carry_run 2 ds b k) = 0"
      by (rule octal_matched_product_xor_zero[OF same])
  qed
qed

ML \<open>
  val checked = @{thms octal_product2_seven_tail_period_two octal_product3_seven_tail_period_two octal_product2_seven_cases octal_product3_seven_cases octal_carry2_one_step_sync octal_carry2_range octal_carry3_range
    octal_carry3_order_and_gap octal_carry3_adjacent_exception octal_adjacent_nat
    octal_carry_equal_forever octal_carry3_ordered_runs
    octal_carry3_persistent_pair_is_period_two octal_carry3_nonperiodic_eventual_sync
    octal_carry2_eventual_sync octal_matched_product_xor_zero octal_sync_yields_zero_high_tail
    octal_xor3_irrational_high_zero_conditional octal_xor2_bounded_high_zero};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted octal carry sync proof";
\<close>

end
