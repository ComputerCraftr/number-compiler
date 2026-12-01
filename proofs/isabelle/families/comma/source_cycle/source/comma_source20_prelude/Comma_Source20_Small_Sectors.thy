theory Comma_Source20_Small_Sectors
  imports Comma_Literal_Unique.Comma_Literal_Unique
    Comma_Arithmetic.Comma_Finite_Period
    Comma_Arithmetic.Comma_Boundary_Primitives
    Comma_Arithmetic.Comma_Child_Classification
begin

lemma comma_source_fixed_iter_mono:
  assumes "j \<le> n"
  shows "comma_fixed_iter f j k \<le> comma_fixed_iter f n k"
  using assms
proof (induction n arbitrary: j)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "j = Suc n")
    case True
    then show ?thesis by simp
  next
    case False
    then have j: "j \<le> n" using Suc.prems by arith
    have "comma_fixed_iter f j k \<le> comma_fixed_iter f n k"
      using Suc.IH[OF j] .
    also have "... \<le> comma_fixed_iter f (Suc n) k"
      by simp
    finally show ?thesis .
  qed
qed

lemma comma_source_fixed_sector_path:
  assumes source: "comma_sector f p k"
    and upper: "comma_fixed_iter f n k < (f + 1) * 10 ^ p"
  shows "comma_literal_path n k (comma_fixed_iter f n k)"
proof -
  have edge: "comma_child (comma_fixed_iter f j k)
      (comma_fixed_iter f (Suc j) k)" if j: "j < n" for j
  proof -
    have bound: "comma_fixed_iter f (Suc j) k \<le> comma_fixed_iter f n k"
      using comma_source_fixed_iter_mono[of "Suc j" n f k] j by simp
    have lower: "f * 10 ^ p \<le> comma_fixed_iter f (Suc j) k"
      using source comma_source_fixed_iter_mono[of 0 "Suc j" f k]
      by (simp add: comma_sector_def)
    have sector: "comma_sector f p (comma_fixed_iter f (Suc j) k)"
      using source lower bound upper
      by (auto simp: comma_sector_def)
    show ?thesis
      unfolding comma_child_def
      apply (rule exI[where x=f], rule exI[where x=p])
      using sector by simp
  qed
  show ?thesis
    using comma_fixed_iter_literal_path[of n f k] edge by blast
qed

lemma comma_source_fixed_period_eval:
  assumes close: "10 dvd L * f"
    and split: "n = t * L + j"
  shows "comma_fixed_iter f n k =
    k + t * comma_period_displacement f (k mod 10) L +
      comma_period_displacement f (k mod 10) j"
  using comma_period_displacement_repeated[OF close,
      of "k mod 10" t j] split
  by (simp add: comma_fixed_iter_displacement)

lemma comma_source_sum_numeral:
  fixes f :: "nat \<Rightarrow> nat"
  shows "(\<Sum>j< numeral n. f j) =
    (\<Sum>j< pred_numeral n. f j) + f (pred_numeral n)"
  by (subst numeral_eq_Suc, rule sum.lessThan_Suc)

lemma comma_source20_startup:
  "comma_literal_path 3 20 107"
proof -
  have terminal: "comma_literal_path 0 107 107"
    by (rule comma_literal_path.zero)
  have path: "comma_literal_path (Suc (Suc (Suc 0))) 20 107"
    using comma_literal_path.step[OF comma_startup(1)
      comma_literal_path.step[OF comma_startup(2)
        comma_literal_path.step[OF comma_startup(3) terminal]]] .
  show ?thesis unfolding numeral_3_eq_3 by (rule path)
qed

lemma comma_source20_small_sector_00:
  "comma_literal_path 2 107 260"
proof -
  have source: "comma_sector 1 2 107"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 1 1 107 = 178"
    using comma_source_fixed_period_eval
      [where L=10 and f=1 and n=1 and t=0 and j=1
        and k=107]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 1 1 107 < (1 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 1 107 178"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 178 260"
    unfolding comma_child_def
    by (rule exI[where x=2], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_01:
  "comma_literal_path 3 260 327"
proof -
  have source: "comma_sector 2 2 260"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 2 2 260 = 284"
    using comma_source_fixed_period_eval
      [where L=5 and f=2 and n=2 and t=0 and j=2
        and k=260]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 2 2 260 < (2 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 2 260 284"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 284 327"
    unfolding comma_child_def
    by (rule exI[where x=3], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_02:
  "comma_literal_path 1 327 401"
proof -
  have source: "comma_sector 3 2 327"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 3 0 327 = 327"
    using comma_source_fixed_period_eval
      [where L=10 and f=3 and n=0 and t=0 and j=0
        and k=327]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 3 0 327 < (3 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 0 327 327"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 327 401"
    unfolding comma_child_def
    by (rule exI[where x=4], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_03:
  "comma_literal_path 3 401 564"
proof -
  have source: "comma_sector 4 2 401"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 4 2 401 = 469"
    using comma_source_fixed_period_eval
      [where L=5 and f=4 and n=2 and t=0 and j=2
        and k=401]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 4 2 401 < (4 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 2 401 469"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 469 564"
    unfolding comma_child_def
    by (rule exI[where x=5], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_04:
  "comma_literal_path 1 564 610"
proof -
  have source: "comma_sector 5 2 564"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 5 0 564 = 564"
    using comma_source_fixed_period_eval
      [where L=2 and f=5 and n=0 and t=0 and j=0
        and k=564]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 5 0 564 < (5 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 0 564 564"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 564 610"
    unfolding comma_child_def
    by (rule exI[where x=6], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_05:
  "comma_literal_path 3 610 709"
proof -
  have source: "comma_sector 6 2 610"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 6 2 610 = 682"
    using comma_source_fixed_period_eval
      [where L=5 and f=6 and n=2 and t=0 and j=2
        and k=610]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 6 2 610 < (6 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 2 610 682"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 682 709"
    unfolding comma_child_def
    by (rule exI[where x=7], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_06:
  "comma_literal_path 1 709 807"
proof -
  have source: "comma_sector 7 2 709"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 7 0 709 = 709"
    using comma_source_fixed_period_eval
      [where L=10 and f=7 and n=0 and t=0 and j=0
        and k=709]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 7 0 709 < (7 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 0 709 709"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 709 807"
    unfolding comma_child_def
    by (rule exI[where x=8], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_07:
  "comma_literal_path 2 807 944"
proof -
  have source: "comma_sector 8 2 807"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 8 1 807 = 885"
    using comma_source_fixed_period_eval
      [where L=5 and f=8 and n=1 and t=0 and j=1
        and k=807]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 8 1 807 < (8 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 1 807 885"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 885 944"
    unfolding comma_child_def
    by (rule exI[where x=9], rule exI[where x=2],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_08:
  "comma_literal_path 2 944 1024"
proof -
  have source: "comma_sector 9 2 944"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 9 1 944 = 993"
    using comma_source_fixed_period_eval
      [where L=10 and f=9 and n=1 and t=0 and j=1
        and k=944]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 9 1 944 < (9 + 1) * 10 ^ 2"
    using endpoint by simp
  have interior: "comma_literal_path 1 944 993"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 993 1024"
    unfolding comma_child_def
    by (rule exI[where x=1], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_09:
  "comma_literal_path 22 1024 2037"
proof -
  have source: "comma_sector 1 3 1024"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 1 21 1024 = 1985"
    using comma_source_fixed_period_eval
      [where L=10 and f=1 and n=21 and t=2 and j=1
        and k=1024]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 1 21 1024 < (1 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 21 1024 1985"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 1985 2037"
    unfolding comma_child_def
    by (rule exI[where x=2], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_10:
  "comma_literal_path 19 2037 3026"
proof -
  have source: "comma_sector 2 3 2037"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 2 18 2037 = 2993"
    using comma_source_fixed_period_eval
      [where L=5 and f=2 and n=18 and t=3 and j=3
        and k=2037]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 2 18 2037 < (2 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 18 2037 2993"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 2993 3026"
    unfolding comma_child_def
    by (rule exI[where x=3], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_11:
  "comma_literal_path 21 3026 4050"
proof -
  have source: "comma_sector 3 3 3026"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 3 20 3026 = 3986"
    using comma_source_fixed_period_eval
      [where L=10 and f=3 and n=20 and t=2 and j=0
        and k=3026]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 3 20 3026 < (3 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 20 3026 3986"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 3986 4050"
    unfolding comma_child_def
    by (rule exI[where x=4], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_12:
  "comma_literal_path 23 4050 5063"
proof -
  have source: "comma_sector 4 3 4050"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 4 22 4050 = 4978"
    using comma_source_fixed_period_eval
      [where L=5 and f=4 and n=22 and t=4 and j=2
        and k=4050]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 4 22 4050 < (4 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 22 4050 4978"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 4978 5063"
    unfolding comma_child_def
    by (rule exI[where x=5], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_13:
  "comma_literal_path 16 5063 6024"
proof -
  have source: "comma_sector 5 3 5063"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 5 15 5063 = 5938"
    using comma_source_fixed_period_eval
      [where L=2 and f=5 and n=15 and t=7 and j=1
        and k=5063]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 5 15 5063 < (5 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 15 5063 5938"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 5938 6024"
    unfolding comma_child_def
    by (rule exI[where x=6], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_14:
  "comma_literal_path 23 6024 7063"
proof -
  have source: "comma_sector 6 3 6024"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 6 22 6024 = 6996"
    using comma_source_fixed_period_eval
      [where L=5 and f=6 and n=22 and t=4 and j=2
        and k=6024]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 6 22 6024 < (6 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 22 6024 6996"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 6996 7063"
    unfolding comma_child_def
    by (rule exI[where x=7], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_15:
  "comma_literal_path 19 7063 8037"
proof -
  have source: "comma_sector 7 3 7063"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 7 18 7063 = 7939"
    using comma_source_fixed_period_eval
      [where L=10 and f=7 and n=18 and t=1 and j=8
        and k=7063]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 7 18 7063 < (7 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 18 7063 7939"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 7939 8037"
    unfolding comma_child_def
    by (rule exI[where x=8], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_16:
  "comma_literal_path 17 8037 9044"
proof -
  have source: "comma_sector 8 3 8037"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 8 16 8037 = 8985"
    using comma_source_fixed_period_eval
      [where L=5 and f=8 and n=16 and t=3 and j=1
        and k=8037]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 8 16 8037 < (8 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 16 8037 8985"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 8985 9044"
    unfolding comma_child_def
    by (rule exI[where x=9], rule exI[where x=3],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_17:
  "comma_literal_path 19 9044 10057"
proof -
  have source: "comma_sector 9 3 9044"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 9 18 9044 = 9996"
    using comma_source_fixed_period_eval
      [where L=10 and f=9 and n=18 and t=1 and j=8
        and k=9044]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 9 18 9044 < (9 + 1) * 10 ^ 3"
    using endpoint by simp
  have interior: "comma_literal_path 18 9044 9996"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 9996 10057"
    unfolding comma_child_def
    by (rule exI[where x=1], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_18:
  "comma_literal_path 217 10057 20025"
proof -
  have source: "comma_sector 1 4 10057"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 1 216 10057 = 19993"
    using comma_source_fixed_period_eval
      [where L=10 and f=1 and n=216 and t=21 and j=6
        and k=10057]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 1 216 10057 < (1 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 216 10057 19993"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 19993 20025"
    unfolding comma_child_def
    by (rule exI[where x=2], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_19:
  "comma_literal_path 192 20025 30030"
proof -
  have source: "comma_sector 2 4 20025"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 2 191 20025 = 29957"
    using comma_source_fixed_period_eval
      [where L=5 and f=2 and n=191 and t=38 and j=1
        and k=20025]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 2 191 20025 < (2 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 191 20025 29957"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 29957 30030"
    unfolding comma_child_def
    by (rule exI[where x=3], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_20:
  "comma_literal_path 209 30030 40038"
proof -
  have source: "comma_sector 3 4 30030"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 3 208 30030 = 39994"
    using comma_source_fixed_period_eval
      [where L=10 and f=3 and n=208 and t=20 and j=8
        and k=30030]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 3 208 30030 < (3 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 208 30030 39994"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 39994 40038"
    unfolding comma_child_def
    by (rule exI[where x=4], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_21:
  "comma_literal_path 226 40038 50023"
proof -
  have source: "comma_sector 4 4 40038"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 4 225 40038 = 49938"
    using comma_source_fixed_period_eval
      [where L=5 and f=4 and n=225 and t=45 and j=0
        and k=40038]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 4 225 40038 < (4 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 225 40038 49938"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 49938 50023"
    unfolding comma_child_def
    by (rule exI[where x=5], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_22:
  "comma_literal_path 167 50023 60019"
proof -
  have source: "comma_sector 5 4 50023"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 5 166 50023 = 59983"
    using comma_source_fixed_period_eval
      [where L=2 and f=5 and n=166 and t=83 and j=0
        and k=50023]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 5 166 50023 < (5 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 166 50023 59983"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 59983 60019"
    unfolding comma_child_def
    by (rule exI[where x=6], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_23:
  "comma_literal_path 179 60019 70064"
proof -
  have source: "comma_sector 6 4 60019"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 6 178 60019 = 69987"
    using comma_source_fixed_period_eval
      [where L=5 and f=6 and n=178 and t=35 and j=3
        and k=60019]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 6 178 60019 < (6 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 178 60019 69987"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 69987 70064"
    unfolding comma_child_def
    by (rule exI[where x=7], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_24:
  "comma_literal_path 192 70064 80009"
proof -
  have source: "comma_sector 7 4 70064"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 7 191 70064 = 79991"
    using comma_source_fixed_period_eval
      [where L=10 and f=7 and n=191 and t=19 and j=1
        and k=70064]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 7 191 70064 < (7 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 191 70064 79991"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 79991 80009"
    unfolding comma_child_def
    by (rule exI[where x=8], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_25:
  "comma_literal_path 172 80009 90046"
proof -
  have source: "comma_sector 8 4 80009"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 8 171 80009 = 89967"
    using comma_source_fixed_period_eval
      [where L=5 and f=8 and n=171 and t=34 and j=1
        and k=80009]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 8 171 80009 < (8 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 171 80009 89967"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 89967 90046"
    unfolding comma_child_def
    by (rule exI[where x=9], rule exI[where x=4],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

lemma comma_source20_small_sector_26:
  "comma_literal_path 185 90046 100003"
proof -
  have source: "comma_sector 9 4 90046"
    by (simp add: comma_sector_def)
  have endpoint: "comma_fixed_iter 9 184 90046 = 99982"
    using comma_source_fixed_period_eval
      [where L=10 and f=9 and n=184 and t=18 and j=4
        and k=90046]
    by (simp add: comma_period_displacement_def comma_source_sum_numeral)
  have upper: "comma_fixed_iter 9 184 90046 < (9 + 1) * 10 ^ 4"
    using endpoint by simp
  have interior: "comma_literal_path 184 90046 99982"
    using comma_source_fixed_sector_path[OF source upper] endpoint
    by simp
  have crossing: "comma_child 99982 100003"
    unfolding comma_child_def
    by (rule exI[where x=1], rule exI[where x=5],
        simp add: comma_sector_def)
  show ?thesis using comma_literal_path_snoc[OF interior crossing]
    by (simp add: One_nat_def numeral_2_eq_2 numeral_3_eq_3)
qed

ML \<open>
  val checked = @{thms comma_source_fixed_iter_mono comma_source_fixed_sector_path
    comma_source20_small_sector_20 comma_source20_small_sector_26};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Comma source20 small sectors depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Comma source20 small sectors proof" else ();
\<close>

end
