theory Pascal_Lucas_Arithmetic
  imports Pascal_Lucas_Source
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
  shows "(\<Prod>j\<in>S. (b::nat)^(2^j) + 1) =
    (\<Sum>A\<in>Pow S. b^(rule90_subset_weight A))"
proof -
  have expansion: "(\<Prod>j\<in>S. (b::nat)^(2^j) + 1) =
      (\<Sum>A\<in>Pow S. \<Prod>j\<in>A. b^(2^j))"
    by (subst prod_add[OF assms]) simp
  show ?thesis using expansion by (simp add: rule90_subset_weight_def power_sum)
qed

lemma rule90_factor_distinct_support:
  assumes "finite S" "inj_on rule90_subset_weight (Pow S)"
  shows "(\<Prod>j\<in>S. (b::nat)^(2^j) + 1) =
    (\<Sum>k\<in>rule90_subset_weight ` Pow S. b^k)"
  using rule90_factor_subsets[OF assms(1)]
    sum.reindex[OF assms(2), where g="\<lambda>k. (b::nat)^k"]
  by simp

lemma rule90_factor_remove:
  assumes "finite S" "j \<in> S"
  shows "(\<Prod>i\<in>S. b^(2^i) + 1) =
    (b^(2^j) + 1) * (\<Prod>i\<in>S - {j}. b^(2^i) + 1)"
  using assms by (simp add: prod.remove)

definition rule90_base_packed :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rule90_base_packed b t = (\<Sum>k\<le>t. if k AND t = k then b^k else 0)"

lemma rule90_factor_to_packed:
  assumes "finite S" "inj_on rule90_subset_weight (Pow S)"
    "rule90_subset_weight ` Pow S = {k. k \<le> t \<and> k AND t = k}"
  shows "(\<Prod>j\<in>S. b^(2^j) + 1) = rule90_base_packed b t"
proof -
  have domain: "{..t} \<inter> {k. k AND t = k} = {k. k \<le> t \<and> k AND t = k}" by auto
  show ?thesis using rule90_factor_distinct_support[OF assms(1,2)] assms(3)
    by (simp add: rule90_base_packed_def sum.If_cases domain)
qed

lemma rule90_base_factor_product:
  "(\<Prod>j\<in>rule90_source_bits t t. b^(2^j) + 1) = rule90_base_packed b t"
proof (rule rule90_factor_to_packed)
  show "finite (rule90_source_bits t t)"
    using rule90_source_bits_subset finite_subset by blast
  show "inj_on rule90_subset_weight (Pow (rule90_source_bits t t))"
    by (rule rule90_weight_injective[OF rule90_source_bits_subset])
  show "rule90_subset_weight ` Pow (rule90_source_bits t t) =
      {k. k \<le> t \<and> k AND t = k}"
    by (rule rule90_source_submask_image) (rule less_exp)
qed

lemma rule90_source_factor_product:
  "(\<Prod>j\<in>rule90_source_bits t t. 4^(2^j) + 1) = rule90_packed t"
  using rule90_base_factor_product[where b=4 and t=t]
  by (simp add: rule90_base_packed_def rule90_packed_def)

lemma rule90_binary_packed_bit:
  "bit (rule90_base_packed 2 t) k = rule90_coefficient t k"
proof -
  let ?S = "{j. j \<le> t \<and> j AND t = j}"
  have subset: "?S \<subseteq> {..<Suc t}" by auto
  have domain: "{..t} \<inter> {j. j AND t = j} = ?S" by auto
  have packed: "rule90_base_packed 2 t = rule90_subset_weight ?S"
    by (simp add: rule90_base_packed_def rule90_subset_weight_def sum.If_cases domain)
  have coeff: "rule90_coefficient t k = (k AND t = k)"
    by (simp add: rule90_coefficient_binomial rule90_lucas_submask)
  have bounded: "rule90_coefficient t k \<Longrightarrow> k \<le> t"
  proof -
    assume active: "rule90_coefficient t k"
    show "k \<le> t"
    proof (rule ccontr)
      assume "\<not> k \<le> t"
      then have "t choose k = 0" by (intro binomial_eq_0) simp
      with active show False by (simp add: rule90_coefficient_binomial)
    qed
  qed
  show ?thesis using rule90_weight_bit[OF subset, of k] packed coeff bounded by auto
qed

lemma rule60_packed_step:
  "rule90_base_packed 2 (Suc t) =
    (rule90_base_packed 2 t XOR push_bit 1 (rule90_base_packed 2 t))"
proof (rule bit_eqI)
  fix k
  show "bit (rule90_base_packed 2 (Suc t)) k =
      bit (rule90_base_packed 2 t XOR push_bit 1 (rule90_base_packed 2 t)) k"
    by (simp only: bit_xor_iff bit_push_bit_iff rule90_binary_packed_bit; cases k; simp)
qed

lemma rule90_packed_zero: "rule90_packed 0 = 1"
  by (simp add: rule90_packed_def)

lemma rule90_base_two_bits_factor:
  assumes base: "1 < (b::nat)"
    and "i \<in> rule90_source_bits t t" "j \<in> rule90_source_bits t t" "i \<noteq> j"
  shows "\<exists>a c. 1 < a \<and> 1 < c \<and> rule90_base_packed b t = a * c"
proof -
  let ?S = "rule90_source_bits t t"
  let ?P = "\<Prod>r\<in>?S - {i,j}. (b::nat)^(2^r) + 1"
  have fin: "finite ?S" using rule90_source_bits_subset finite_subset by blast
  have member: "j \<in> ?S - {i}" using assms by auto
  have positive: "0 < ?P" by (rule prod_pos) (use base in simp)
  have bound: "(b::nat)^(2^j) + 1 \<le> ((b::nat)^(2^j) + 1) * ?P"
  proof -
    have one: "1 \<le> ?P" using positive by simp
    have "((b::nat)^(2^j) + 1) * 1 \<le> ((b::nat)^(2^j) + 1) * ?P"
      by (rule mult_le_mono2[OF one])
    then show ?thesis by simp
  qed
  have factor: "1 < (b::nat)^(2^j) + 1" using base by simp
  have remainder: "1 < ((b::nat)^(2^j) + 1) * ?P"
    using factor bound by (rule less_le_trans)
  have split: "rule90_base_packed b t = ((b::nat)^(2^i) + 1) *
      (((b::nat)^(2^j) + 1) * ?P)"
  proof -
    note inner = rule90_factor_remove[where b=b, OF finite_Diff[OF fin] member]
    note outer = rule90_factor_remove[where b=b, OF fin assms(2)]
    have sets: "(?S - {i}) - {j} = ?S - {i,j}" by auto
    show ?thesis unfolding rule90_base_factor_product[where b=b and t=t, symmetric]
      by (simp only: outer inner sets)
  qed
  show ?thesis using split remainder by (intro exI[of _ "(b::nat)^(2^i) + 1"]
      exI[of _ "((b::nat)^(2^j) + 1) * ?P"]) (use base in simp)

qed

lemma rule90_two_bits_factor:
  assumes "i \<in> rule90_source_bits t t" "j \<in> rule90_source_bits t t" "i \<noteq> j"
  shows "\<exists>a b. 1 < a \<and> 1 < b \<and> rule90_packed t = a * b"
  using rule90_base_two_bits_factor[where b=4 and i=i and t=t and j=j] assms
  by (simp add: rule90_base_packed_def rule90_packed_def)

lemma rule90_packed_single_bit:
  "rule90_packed (2^i) = 2^(2^(Suc i)) + 1"
proof -
  have "rule90_source_bits (2^i) (2^i) = {i}"
    by (auto simp: rule90_source_bits_def bit_exp_iff)
  then have row: "rule90_packed (2^i) = 4^(2^i) + 1"
    using rule90_source_factor_product[of "2^i"] by simp
  have power: "(2::nat)^(2^(Suc i)) = 4^(2^i)"
  proof -
    have e: "(2::nat)^(Suc i) = 2 * 2^i" by (rule power_Suc)
    show ?thesis by (simp only: e power_mult) simp
  qed
  show ?thesis by (simp only: row power)
qed

lemma rule90_binary_zero: "rule90_base_packed 2 0 = 1"
  by (simp add: rule90_base_packed_def)

lemma rule90_binary_single_bit:
  "rule90_base_packed 2 (2^i) = 2^(2^i) + 1"
proof -
  have "rule90_source_bits (2^i) (2^i) = {i}"
    by (auto simp: rule90_source_bits_def bit_exp_iff)
  with rule90_base_factor_product[where b=2 and t="2^i"] show ?thesis by simp
qed

lemma rule90_few_source_bits:
  assumes "n < 2^k"
  shows "card (rule90_source_bits k n) \<le> 1 \<longleftrightarrow>
    n = 0 \<or> (\<exists>i<k. n = 2^i)"
proof -
  let ?S = "rule90_source_bits k n"
  have fin: "finite ?S" using rule90_source_bits_subset finite_subset by blast
  have wt: "rule90_subset_weight ?S = n" by (rule rule90_source_bits_weight[OF assms])
  show ?thesis
  proof
    assume small: "card ?S \<le> 1"
    show "n = 0 \<or> (\<exists>i<k. n = 2^i)"
    proof (cases "?S = {}")
      case True
      with wt show ?thesis by (simp add: rule90_subset_weight_def)
    next
      case False
      have "0 < card ?S" using False fin by (simp add: card_gt_0_iff)
      with small have "card ?S = 1" by arith
      then obtain i where single: "?S = {i}" by (elim card_1_singletonE)
      have index: "i < k" using rule90_source_bits_subset[of k n] single by auto
      have power: "n = 2^i" using wt by (simp add: single rule90_subset_weight_def)
      show ?thesis using index power by blast
    qed
  next
    assume "n = 0 \<or> (\<exists>i<k. n = 2^i)"
    then show "card ?S \<le> 1"
    proof
      assume "n = 0"
      then show ?thesis by (simp add: rule90_source_bits_def)
    next
      assume "\<exists>i<k. n = 2^i"
      then obtain i where "i < k" "n = 2^i" by blast
      then have "?S = {i}" by (auto simp: rule90_source_bits_def bit_exp_iff)
      then show ?thesis by simp
    qed
  qed
qed

lemma rule90_multibit_count:
  "card {n. n < 2^k \<and> 2 \<le> card (rule90_source_bits k n)} = 2^k - k - 1"
proof -
  let ?I = "{..<(2::nat)^k}"
  let ?E = "insert 0 ((\<lambda>i. (2::nat)^i) ` {..<k})"
  have inj: "inj_on (\<lambda>i. (2::nat)^i) {..<k}"
    by (auto simp: inj_on_def)
  have subset: "?E \<subseteq> ?I"
    by (auto simp: power_strict_increasing_iff)
  have fresh: "0 \<notin> (\<lambda>i. (2::nat)^i) ` {..<k}" by auto
  have ce: "card ?E = Suc k" using fresh by (simp add: card_image[OF inj])
  have ident: "{n. n < 2^k \<and> 2 \<le> card (rule90_source_bits k n)} = ?I - ?E"
  proof (rule set_eqI)
    fix n
    have two: "2 \<le> m \<longleftrightarrow> \<not> (m \<le> 1)" for m :: nat by arith
    show "n \<in> {n. n < 2^k \<and> 2 \<le> card (rule90_source_bits k n)} \<longleftrightarrow> n \<in> ?I - ?E"
    proof (cases "n < 2^k")
      case True
      have few: "card (rule90_source_bits k n) \<le> 1 \<longleftrightarrow> n \<in> ?E"
        using rule90_few_source_bits[OF True] by (auto simp: image_iff)
      show ?thesis using True by (simp only: mem_Collect_eq Diff_iff lessThan_iff two few)
    next
      case False
      then show ?thesis by simp
    qed
  qed
  have difference: "card (?I - ?E) = card ?I - card ?E"
    by (rule card_Diff_subset) (use subset in auto)
  show ?thesis using difference ce by (simp add: ident)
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

lemma rule90_binary_ones:
  "rule90_base_packed 2 (2^r - 1) = 2^(2^r) - 1"
proof -
  have sum_twos: "(\<Sum>k<m. (2::nat)^k) = 2^m - 1" for m
  proof -
    have "(\<Sum>k<m. (2::nat)^k) + 1 = 2^m"
    proof (induction m)
      case 0
      then show ?case by simp
    next
      case (Suc m)
      have "(\<Sum>k<Suc m. (2::nat)^k) = (\<Sum>k<m. 2^k) + 2^m"
        by (rule sum.lessThan_Suc)
      then show ?case using Suc.IH by (simp add: power_Suc; linarith)
    qed
    then show ?thesis by arith
  qed
  have positive: "0 < (2::nat)^r" by simp
  have range: "{..(2::nat)^r - 1} = {..<2^r}"
    using positive by (intro set_eqI; simp only: atMost_iff lessThan_iff; arith)
  have "rule90_base_packed 2 (2^r - 1) = (\<Sum>k<2^r. (2::nat)^k)"
    unfolding rule90_base_packed_def range
  proof (rule sum.cong[OF refl])
    fix x :: nat assume "x \<in> {..<2^r}"
    then have "x < (2::nat)^r" by simp
    then have "x AND (2^r - 1) = x" by (rule rule90_dyadic_submask_cover)
    then show "(if x AND (2^r - 1) = x then (2::nat)^x else 0) = 2^x"
      by (rule if_P)
  qed
  then show ?thesis by (simp add: sum_twos)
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
   rule90_base_factor_product
   rule90_source_factor_product
   rule90_binary_packed_bit
   rule60_packed_step
   rule90_packed_zero
   rule90_base_two_bits_factor
   rule90_two_bits_factor
   rule90_packed_single_bit
   rule90_binary_zero
   rule90_binary_single_bit
   rule90_few_source_bits
   rule90_multibit_count
   rule90_half_base_if_cover
   rule90_missing_submask_strict
   rule90_half_base_iff_cover
   rule90_dyadic_submask_cover
   rule90_binary_ones
   rule90_dyadic_half_base
   rule90_cover_is_dyadic
   rule90_half_base_iff_dyadic};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
