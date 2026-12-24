theory Rule90_Source_Bridge
  imports Main
begin

unbundle bit_operations_syntax

text \<open>The two-sided chart keeps the exterior explicit.  This leaf does not
  assert that a physical reversal source supplies this chart.\<close>

definition rule90_step :: "(int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> bool" where
  "rule90_step row x = (row x \<noteq> row (x - 2))"

primrec rule90_source :: "nat \<Rightarrow> int \<Rightarrow> bool" where
  "rule90_source 0 x = (x = 0)"
| "rule90_source (Suc t) x = rule90_step (rule90_source t) x"

lemma rule90_source_step:
  "rule90_source (Suc t) x =
    (rule90_source t x \<noteq> rule90_source t (x - 2))"
  by (simp add: rule90_step_def)

lemma rule90_source_negative:
  "x < 0 \<Longrightarrow> \<not> rule90_source t x"
  by (induction t arbitrary: x) (auto simp: rule90_step_def)

lemma rule90_source_odd_position:
  "odd x \<Longrightarrow> \<not> rule90_source t x"
  by (induction t arbitrary: x) (auto simp: rule90_step_def)

primrec rule90_coefficient :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "rule90_coefficient 0 k = (k = 0)"
| "rule90_coefficient (Suc t) k =
    (rule90_coefficient t k \<noteq>
      (if k = 0 then False else rule90_coefficient t (k - 1)))"

lemma rule90_even_position_coefficient:
  "rule90_source t (int (2 * k)) = rule90_coefficient t k"
proof (induction t arbitrary: k)
  case 0
  then show ?case by simp
next
  case (Suc t)
  show ?case
  proof (cases k)
    case 0
    then show ?thesis
      using Suc.IH[of 0] rule90_source_negative[of "-2" t]
      by (simp add: rule90_step_def)
  next
    case (Suc n)
    then show ?thesis
      using Suc.IH[of "Suc n"] Suc.IH[of n]
      by (simp add: rule90_step_def algebra_simps)
  qed
qed

lemma rule90_coefficient_binomial:
  "rule90_coefficient t k = odd (t choose k)"
proof (induction t arbitrary: k)
  case 0
  then show ?case by (cases k) simp_all
next
  case (Suc t)
  then show ?case by (cases k) (auto simp: odd_add)
qed

lemma rule90_even_position_binomial:
  "rule90_source t (int (2 * k)) = odd (t choose k)"
  by (rule trans[OF rule90_even_position_coefficient rule90_coefficient_binomial])

lemma rule90_binomial_double:
  "(odd ((2*n) choose (2*k)) = odd (n choose k)) \<and>
    \<not> odd ((2*n) choose (Suc (2*k)))"
proof (induction n arbitrary: k)
  case 0
  then show ?case by (cases k) simp_all
next
  case (Suc n)
  have twice_n: "2 * Suc n = Suc (Suc (2*n))" by simp
  show ?case
  proof (cases k)
    case 0
    then show ?thesis
      using Suc.IH[of 0]
      by (simp add: twice_n odd_add)
  next
    case (Suc j)
    have twice_k: "2 * Suc j = Suc (Suc (2*j))" by simp
    then show ?thesis
      using Suc.IH[of j] Suc.IH[of "Suc j"]
      by (simp add: Suc twice_n twice_k odd_add)
  qed
qed

lemma rule90_binomial_double_odd:
  "(odd (Suc (2*n) choose (2*k)) = odd (n choose k)) \<and>
    (odd (Suc (2*n) choose (Suc (2*k))) = odd (n choose k))"
proof (cases k)
  case 0
  then show ?thesis using rule90_binomial_double[of n 0] by (simp add: odd_add)
next
  case (Suc j)
  have twice_k: "2 * Suc j = Suc (Suc (2*j))" by simp
  then show ?thesis
    using rule90_binomial_double[of n j] rule90_binomial_double[of n "Suc j"]
    by (simp add: Suc twice_k odd_add)
qed

lemma rule90_submask_even_even:
  fixes k n :: nat
  shows "((2*k) AND (2*n) = 2*k) = (k AND n = k)"
  by (subst and_rec) simp

lemma rule90_even_double_neq_suc_double:
  fixes a b :: nat
  shows "2*a \<noteq> Suc (2*b)"
  by presburger

lemma rule90_submask_odd_even:
  fixes k n :: nat
  shows "Suc (2*k) AND (2*n) \<noteq> Suc (2*k)"
  by (subst and_rec) (simp add: rule90_even_double_neq_suc_double)

lemma rule90_submask_even_odd:
  fixes k n :: nat
  shows "((2*k) AND Suc (2*n) = 2*k) = (k AND n = k)"
  by (subst and_rec) simp

lemma rule90_submask_odd_odd:
  fixes k n :: nat
  shows "(Suc (2*k) AND Suc (2*n) = Suc (2*k)) = (k AND n = k)"
  by (subst and_rec) simp

lemma rule90_lucas_submask:
  "odd (t choose k) = (k AND t = k)"
proof (induction t arbitrary: k rule: nat_bit_induct)
  case zero
  then show ?case by (cases k) simp_all
next
  case (even n)
  show ?case
  proof (cases "even k")
    case True
    then obtain j where "k = 2*j" by (auto elim: evenE)
    then show ?thesis
      using even.IH[of j] rule90_binomial_double[of n j]
      by (simp add: rule90_submask_even_even)
  next
    case False
    then obtain j where "k = Suc (2*j)" by (auto elim: oddE)
    then show ?thesis
      using rule90_binomial_double[of n j]
      by (simp add: rule90_submask_odd_even)
  qed
next
  case (odd n)
  show ?case
  proof (cases "even k")
    case True
    then obtain j where "k = 2*j" by (auto elim: evenE)
    then show ?thesis
      using odd.IH[of j] rule90_binomial_double_odd[of n j]
      by (simp add: rule90_submask_even_odd)
  next
    case False
    then obtain j where "k = Suc (2*j)" by (auto elim: oddE)
    then show ?thesis
      using odd.IH[of j] rule90_binomial_double_odd[of n j]
      by (simp add: rule90_submask_odd_odd)
  qed
qed

lemma rule90_source_even_submask:
  "rule90_source t (int (2*k)) = (k AND t = k)"
  by (rule trans[OF rule90_even_position_binomial rule90_lucas_submask])

text \<open>The unconditional submask theorem above is staged for kernel
  validation.  The following conditional form also records the exact
  independent parity premise; neither theorem issues a physical seam.\<close>

lemma rule90_submask_from_lucas:
  assumes lucas: "\<And>k. odd (t choose k) = (k AND t = k)"
  shows "rule90_source t (int (2 * k)) = (k AND t = k)"
  by (rule trans[OF rule90_even_position_binomial lucas])

lemma rule90_step_equal_on_demand:
  assumes "physical x = rule90_source t x"
    and "physical (x - 2) = rule90_source t (x - 2)"
    and "next x = rule90_step physical x"
  shows "next x = rule90_source (Suc t) x"
  using assms by (simp add: rule90_step_def)

lemma rule90_step_equal_on_window:
  assumes halo: "\<And>x. x \<in> demand \<union> ((\<lambda>x. x - 2) ` demand)
    \<Longrightarrow> physical x = rule90_source t x"
    and transition: "\<And>x. x \<in> demand \<Longrightarrow> next x = rule90_step physical x"
  shows "\<And>x. x \<in> demand \<Longrightarrow> next x = rule90_source (Suc t) x"
  using halo transition rule90_step_equal_on_demand by blast

ML \<open>
 val checked = @{thms
   rule90_source_step
   rule90_source_negative
   rule90_source_odd_position
   rule90_even_position_coefficient
   rule90_coefficient_binomial
   rule90_even_position_binomial
   rule90_binomial_double
   rule90_binomial_double_odd
   rule90_submask_even_even
   rule90_even_double_neq_suc_double
   rule90_submask_odd_even
   rule90_submask_even_odd
   rule90_submask_odd_odd
   rule90_lucas_submask
   rule90_source_even_submask
   rule90_submask_from_lucas
   rule90_step_equal_on_demand
   rule90_step_equal_on_window};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
