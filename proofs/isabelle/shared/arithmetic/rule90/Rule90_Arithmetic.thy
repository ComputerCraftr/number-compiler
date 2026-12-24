theory Rule90_Arithmetic
  imports Rule90_Source_Bridge
begin

unbundle bit_operations_syntax

definition rule90_packed :: "nat \<Rightarrow> nat" where
  "rule90_packed t = (\<Sum>k\<le>t. if k AND t = k then 4^k else 0)"

lemma rule90_four_geometric:
  "3 * (\<Sum>j<m. (4::nat)^j) + 1 = 4^m"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have "(\<Sum>j<Suc m. (4::nat)^j) = (\<Sum>j<m. 4^j) + 4^m"
    by (rule sum.lessThan_Suc)
  then show ?case using Suc.IH by (simp add: power_Suc; linarith)
qed

lemma rule90_four_sum:
  "(\<Sum>j<m. (4::nat)^j) = (4^m - 1) div 3"
proof -
  have "4^m - 1 = 3 * (\<Sum>j<m. (4::nat)^j)"
    using rule90_four_geometric[of m] by linarith
  then show ?thesis by simp
qed

lemma rule90_packed_source_sum:
  "rule90_packed t =
    (\<Sum>k\<le>t. if rule90_source t (int (2*k)) then 4^k else 0)"
  by (simp only: rule90_packed_def rule90_source_even_submask)

definition rule90_subset_weight :: "nat set \<Rightarrow> nat" where
  "rule90_subset_weight A = (\<Sum>j\<in>A. 2^j)"

lemma rule90_weight_horner:
  assumes "A \<subseteq> {..<N}"
  shows "rule90_subset_weight A =
    horner_sum of_bool (2::nat) (map (\<lambda>j. j \<in> A) [0..<N])"
proof -
  have intersection: "{0..<N} \<inter> A = A" using assms by auto
  show ?thesis
    by (simp add: rule90_subset_weight_def horner_sum_eq_sum sum.If_cases intersection)
qed

lemma rule90_weight_bit:
  assumes "A \<subseteq> {..<N}"
  shows "bit (rule90_subset_weight A) j = (j \<in> A)"
proof (cases "j < N")
  case True
  then show ?thesis using rule90_weight_horner[OF assms]
    by (simp add: bit_horner_sum_bit_iff)
next
  case False
  then have "j \<notin> A" using assms by auto
  with False show ?thesis using rule90_weight_horner[OF assms]
    by (simp add: bit_horner_sum_bit_iff)
qed

lemma rule90_weight_injective:
  assumes "S \<subseteq> {..<N}"
  shows "inj_on rule90_subset_weight (Pow S)"
proof (rule inj_onI)
  fix A B
  assume "A \<in> Pow S" "B \<in> Pow S"
    and eq: "rule90_subset_weight A = rule90_subset_weight B"
  then have a: "A \<subseteq> {..<N}" and b: "B \<subseteq> {..<N}"
    using assms by auto
  show "A = B"
  proof (rule set_eqI)
    fix j
    have "(j \<in> A) = bit (rule90_subset_weight A) j"
      by (rule rule90_weight_bit[OF a, symmetric])
    also have "... = bit (rule90_subset_weight B) j" by (simp only: eq)
    also have "... = (j \<in> B)" by (rule rule90_weight_bit[OF b])
    finally show "(j \<in> A) = (j \<in> B)" .
  qed
qed

definition rule90_source_bits :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "rule90_source_bits N t = {j. j < N \<and> bit t j}"

lemma rule90_source_bits_subset:
  "rule90_source_bits N t \<subseteq> {..<N}"
  by (auto simp: rule90_source_bits_def)

lemma rule90_source_bits_weight:
  assumes "t < 2^N"
  shows "rule90_subset_weight (rule90_source_bits N t) = t"
proof (rule bit_eqI)
  fix j
  have trunc: "take_bit N t = t" using assms by (simp add: take_bit_nat_eq_self_iff)
  have in_range: "bit t j \<Longrightarrow> j < N"
  proof -
    assume "bit t j"
    then have "bit (take_bit N t) j" using trunc by simp
    then show "j < N" by (simp add: bit_take_bit_iff)
  qed
  have weight: "bit (rule90_subset_weight (rule90_source_bits N t)) j =
      (j \<in> rule90_source_bits N t)"
    by (rule rule90_weight_bit[where N=N]) (rule rule90_source_bits_subset)
  show "bit (rule90_subset_weight (rule90_source_bits N t)) j = bit t j"
    using weight in_range by (auto simp: rule90_source_bits_def)
qed

lemma rule90_source_submask_image:
  assumes bound: "t < 2^N"
  shows "rule90_subset_weight ` Pow (rule90_source_bits N t) =
    {k. k \<le> t \<and> k AND t = k}"
proof (rule equalityI)
  show "rule90_subset_weight ` Pow (rule90_source_bits N t)
    \<subseteq> {k. k \<le> t \<and> k AND t = k}"
  proof
    fix k assume "k \<in> rule90_subset_weight ` Pow (rule90_source_bits N t)"
    then obtain A where a: "A \<subseteq> rule90_source_bits N t"
      and k: "k = rule90_subset_weight A" by auto
    have subset: "A \<subseteq> {..<N}"
      using a rule90_source_bits_subset by blast
    have bit_subset: "k AND t = k"
    proof (unfold k, rule bit_eqI)
      fix j
      assume "possible_bit TYPE(nat) j"
      have weight: "bit (rule90_subset_weight A) j = (j \<in> A)"
        by (rule rule90_weight_bit[OF subset])
      show "bit (rule90_subset_weight A AND t) j = bit (rule90_subset_weight A) j"
        using a weight by (auto simp: bit_and_iff rule90_source_bits_def)
    qed
    have finite_source: "finite (rule90_source_bits N t)"
      using rule90_source_bits_subset finite_subset by blast
    have "rule90_subset_weight A \<le> rule90_subset_weight (rule90_source_bits N t)"
      unfolding rule90_subset_weight_def by (rule sum_mono2[OF finite_source a]) simp
    then have "k \<le> t" using k rule90_source_bits_weight[OF bound] by simp
    with bit_subset show "k \<in> {k. k \<le> t \<and> k AND t = k}" by simp
  qed
  show "{k. k \<le> t \<and> k AND t = k}
    \<subseteq> rule90_subset_weight ` Pow (rule90_source_bits N t)"
  proof
    fix k assume k: "k \<in> {k. k \<le> t \<and> k AND t = k}"
    define A where "A = {j \<in> rule90_source_bits N t. bit k j}"
    have a: "A \<subseteq> rule90_source_bits N t" by (auto simp: A_def)
    have subset: "A \<subseteq> {..<N}"
      using a rule90_source_bits_subset by blast
    have trunc: "take_bit N t = t" using bound by (simp add: take_bit_nat_eq_self_iff)
    have "rule90_subset_weight A = k"
    proof (rule bit_eqI)
      fix j
      have source_bit: "bit k j \<Longrightarrow> bit t j"
      proof -
        assume bj: "bit k j"
        have mask: "k AND t = k" using k by simp
        have "bit (k AND t) j" using bj by (simp only: mask)
        then show "bit t j" by (simp only: bit_and_iff)
      qed
      have in_range: "bit t j \<Longrightarrow> j < N"
      proof -
        assume "bit t j"
        then have "bit (take_bit N t) j" using trunc by simp
        then show "j < N" by (simp add: bit_take_bit_iff)
      qed
      have weight: "bit (rule90_subset_weight A) j = (j \<in> A)"
        by (rule rule90_weight_bit[OF subset])
      show "bit (rule90_subset_weight A) j = bit k j"
        using weight source_bit in_range
        by (auto simp: A_def rule90_source_bits_def)
    qed
    with a show "k \<in> rule90_subset_weight ` Pow (rule90_source_bits N t)" by auto
  qed
qed

lemma rule90_factor_subsets:
  assumes "finite S"
  shows "(\<Prod>j\<in>S. (4::nat)^(2^j) + 1) =
    (\<Sum>A\<in>Pow S. 4^(rule90_subset_weight A))"
proof -
  have expansion: "(\<Prod>j\<in>S. (4::nat)^(2^j) + 1) =
      (\<Sum>A\<in>Pow S. \<Prod>j\<in>A. 4^(2^j))"
    by (subst prod_add[OF assms]) simp
  show ?thesis using expansion by (simp add: rule90_subset_weight_def power_sum)
qed

lemma rule90_factor_distinct_support:
  assumes "finite S" "inj_on rule90_subset_weight (Pow S)"
  shows "(\<Prod>j\<in>S. (4::nat)^(2^j) + 1) =
    (\<Sum>k\<in>rule90_subset_weight ` Pow S. 4^k)"
  using rule90_factor_subsets[OF assms(1)]
    sum.reindex[OF assms(2), where g="\<lambda>k. (4::nat)^k"]
  by simp

lemma rule90_factor_remove:
  assumes "finite S" "j \<in> S"
  shows "(\<Prod>i\<in>S. 4^(2^i) + 1) =
    (4^(2^j) + 1) * (\<Prod>i\<in>S - {j}. 4^(2^i) + 1)"
  using assms by (simp add: prod.remove)

lemma rule90_factor_to_packed:
  assumes "finite S" "inj_on rule90_subset_weight (Pow S)"
    "rule90_subset_weight ` Pow S = {k. k \<le> t \<and> k AND t = k}"
  shows "(\<Prod>j\<in>S. 4^(2^j) + 1) = rule90_packed t"
proof -
  have domain: "{..t} \<inter> {k. k AND t = k} = {k. k \<le> t \<and> k AND t = k}" by auto
  show ?thesis using rule90_factor_distinct_support[OF assms(1,2)] assms(3)
    by (simp add: rule90_packed_def sum.If_cases domain)
qed

lemma rule90_source_factor_product:
  "(\<Prod>j\<in>rule90_source_bits t t. 4^(2^j) + 1) = rule90_packed t"
proof (rule rule90_factor_to_packed)
  show "finite (rule90_source_bits t t)"
    using rule90_source_bits_subset finite_subset by blast
  show "inj_on rule90_subset_weight (Pow (rule90_source_bits t t))"
    by (rule rule90_weight_injective[OF rule90_source_bits_subset])
  show "rule90_subset_weight ` Pow (rule90_source_bits t t) =
      {k. k \<le> t \<and> k AND t = k}"
    by (rule rule90_source_submask_image) (rule less_exp)
qed

lemma rule90_half_base_if_cover:
  assumes positive: "m > 0"
    and cover: "\<And>k. k < m \<Longrightarrow> k AND (m - 1) = k"
  shows "2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)"
proof -
  have interval: "{..m - 1} = {..<m}" using positive by auto
  have "rule90_packed (m - 1) = (\<Sum>k<m. 4^k)"
    unfolding rule90_packed_def interval
    by (rule sum.cong[OF refl]) (use cover in auto)
  also have "... = (4^m - 1) div 3"
    by (rule rule90_four_sum)
  finally show ?thesis by simp
qed

lemma rule90_missing_submask_strict:
  assumes "m > 0" "k < m" "k AND (m - 1) \<noteq> k"
  shows "rule90_packed (m - 1) < (\<Sum>j<m. 4^j)"
proof -
  have interval: "{..m - 1} = {..<m}" using assms(1) by auto
  show ?thesis
    unfolding rule90_packed_def interval
    apply (rule sum_strict_mono_strong[where a=k])
    using assms by auto
qed

lemma rule90_half_base_iff_cover:
  assumes positive: "m > 0"
  shows "(2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)) =
    (\<forall>k<m. k AND (m - 1) = k)"
proof
  assume equality: "2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)"
  show "\<forall>k<m. k AND (m - 1) = k"
  proof (rule allI, rule impI)
    fix k
    assume less: "k < m"
    show "k AND (m - 1) = k"
    proof (rule ccontr)
      assume missing: "k AND (m - 1) \<noteq> k"
      have "rule90_packed (m - 1) < (\<Sum>j<m. 4^j)"
        by (rule rule90_missing_submask_strict[OF positive less missing])
      then show False using equality rule90_four_sum[of m] by simp
    qed
  qed
next
  assume "\<forall>k<m. k AND (m - 1) = k"
  then show "2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)"
    by (intro rule90_half_base_if_cover[OF positive]) auto
qed

lemma rule90_dyadic_submask_cover:
  fixes k r :: nat
  assumes "k < 2^r"
  shows "k AND (2^r - 1) = k"
proof -
  have "k AND (2^r - 1) = take_bit r k"
    by (simp add: take_bit_eq_mask mask_eq_exp_minus_1)
  also have "... = k" using assms by (simp add: take_bit_nat_eq_self_iff)
  finally show ?thesis .
qed

lemma rule90_dyadic_half_base:
  "2 * rule90_packed (2^r - 1) = 2 * ((4^(2^r) - 1) div 3)"
  by (rule rule90_half_base_if_cover, simp, rule rule90_dyadic_submask_cover, assumption)

lemma rule90_cover_is_dyadic:
  fixes m :: nat
  assumes positive: "m > 0"
    and cover: "\<And>k. k < m \<Longrightarrow> k AND (m - 1) = k"
  shows "\<exists>r. m = 2^r"
  using positive cover
proof (induction m rule: nat_bit_induct)
  case zero
  then show ?case by simp
next
  case (even n)
  have npos: "n > 0" using even.hyps by simp
  have last: "2*n - 1 = Suc (2*(n-1))" using npos by presburger
  have ncover: "\<And>k. k < n \<Longrightarrow> k AND (n - 1) = k"
  proof -
    fix k assume less: "k < n"
    have "(2*k) AND (2*n - 1) = 2*k"
      by (rule even.prems(2)) (use less in simp)
    then show "k AND (n - 1) = k"
      by (simp only: last rule90_submask_even_odd)
  qed
  obtain r where "n = 2^r" using even.IH[OF npos ncover] by blast
  then show ?case by (intro exI[of _ "Suc r"]) simp
next
  case (odd n)
  show ?case
  proof (cases "n = 0")
    case True
    then show ?thesis by (intro exI[of _ 0]) simp
  next
    case False
    have "1 AND (Suc (2*n) - 1) = 1"
      by (rule odd.prems(2)) (use False in simp)
    moreover have "1 AND (2*n) = 0" by (subst and_rec) simp
    ultimately show ?thesis by simp
  qed
qed

lemma rule90_half_base_iff_dyadic:
  assumes "m > 0"
  shows "(2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)) =
    (\<exists>r. m = 2^r)"
proof
  assume "2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)"
  then show "\<exists>r. m = 2^r"
    using rule90_half_base_iff_cover[OF assms] rule90_cover_is_dyadic[OF assms]
    by blast
next
  assume "\<exists>r. m = 2^r"
  then show "2 * rule90_packed (m - 1) = 2 * ((4^m - 1) div 3)"
    using rule90_dyadic_half_base by blast
qed

ML \<open>
 val checked = @{thms
   rule90_four_geometric
   rule90_four_sum
   rule90_packed_source_sum
   rule90_weight_horner
   rule90_weight_bit
   rule90_weight_injective
   rule90_source_bits_subset
   rule90_source_bits_weight
   rule90_source_submask_image
   rule90_factor_subsets
   rule90_factor_distinct_support
   rule90_factor_remove
   rule90_factor_to_packed
   rule90_source_factor_product
   rule90_half_base_if_cover
   rule90_missing_submask_strict
   rule90_half_base_iff_cover
   rule90_dyadic_submask_cover
   rule90_dyadic_half_base
   rule90_cover_is_dyadic
   rule90_half_base_iff_dyadic};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
