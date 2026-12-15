theory Mahler_Quarter_Stream
  imports "HOL-Library.Multiset"
begin

text \<open>The wrapped range is represented by one interval or two disjoint
intervals. Both endpoints are inclusive. Multiplicity belongs to the
stream merge independently of this range partition.\<close>

definition mahler_cyclic_window :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "mahler_cyclic_window modulus start finish x \<longleftrightarrow>
    0 \<le> x \<and> x < modulus \<and>
    (if start \<le> finish then start \<le> x \<and> x \<le> finish
     else start \<le> x \<or> x \<le> finish)"

lemma mahler_cyclic_window_unwrap:
  assumes "0 < modulus" "0 \<le> start" "start < modulus"
    "0 \<le> finish" "finish < modulus" "finish < start"
  shows "mahler_cyclic_window modulus start finish x \<longleftrightarrow>
    (start \<le> x \<and> x < modulus) \<or> (0 \<le> x \<and> x \<le> finish)"
    and "\<not> ((start \<le> x \<and> x < modulus) \<and> (0 \<le> x \<and> x \<le> finish))"
  using assms unfolding mahler_cyclic_window_def by auto

lemma mahler_cyclic_window_nowrap:
  assumes "0 \<le> start" "finish < modulus" "start \<le> finish"
  shows "mahler_cyclic_window modulus start finish x \<longleftrightarrow>
    start \<le> x \<and> x \<le> finish"
  using assms unfolding mahler_cyclic_window_def by auto

lemma mahler_strict_shifted_window:
  fixes modulus high distance v :: int
  assumes "0 < modulus" "0 \<le> high" "high < modulus"
    "0 \<le> v" "v < modulus" "0 < distance" "distance \<le> modulus"
  shows "(if v \<le> high then high-v else high-v+modulus) < distance
    \<longleftrightarrow>
    (if 0 \<le> high-distance+1 then
      high-distance+1 \<le> v \<and> v \<le> high
     else v \<le> high \<or> modulus+high-distance+1 \<le> v)"
  using assms by (auto split: if_splits; arith)

lemma mahler_stream_merge_spec:
  fixes streams :: "nat list list"
  shows "sorted (sort (concat streams)) \<and>
    mset (sort (concat streams)) = mset (concat streams)"
  by simp

lemma mahler_cyclic_row_rotation_multiplicity:
  "mset (drop n xs @ take n xs) = mset xs"
  by (metis append_take_drop_id mset_append add.commute)

lemma mahler_wrapped_row_sorted:
  fixes low high :: "int list"
  assumes "sorted low" "sorted high"
    "\<forall>x \<in> set low. \<forall>y \<in> set high. y \<le> x"
  shows "sorted (high @ low)"
  using assms by (auto simp: sorted_append)

lemma mahler_heap_pop_preserves_multiplicity:
  fixes before after :: "nat list list"
  shows "mset (concat (before @ ((x # xs) # after))) =
    {#x#} + mset (concat (before @ (xs # after)))"
  by (simp add: add.assoc add.commute add.left_commute)

lemma mahler_heap_pop_preserves_order:
  fixes x :: nat
  assumes "sorted emitted" "\<forall>y \<in> set emitted. y \<le> x"
    "sorted rest" "\<forall>y \<in> set rest. x \<le> y"
  shows "sorted (emitted @ (x # rest))"
  using assms by (auto simp: sorted_append intro: order_trans)



lemma mahler_shifted_cyclic_interval:
  fixes modulus v h a :: int
  assumes "0 < modulus" "0 \<le> v" "v < modulus"
    "0 \<le> h" "h < modulus" "0 \<le> a" "a < modulus"
  defines "t \<equiv> if v+a \<ge> modulus then v+a-modulus else v+a"
  shows "(if v \<le> h then h-v else h-v+modulus) \<le> a \<longleftrightarrow>
    (h \<le> t \<and> t \<le> h+a) \<or>
    (t < a \<and> h \<le> t+modulus \<and> t+modulus \<le> h+a)"
    and "\<not> ((h \<le> t \<and> t \<le> h+a) \<and>
      (t < a \<and> h \<le> t+modulus \<and> t+modulus \<le> h+a))"
  using assms unfolding t_def by (auto split: if_splits; arith)+


lemma mahler_wrapped_translated_runs_sorted:
  fixes low high :: "int list" and shift modulus :: int
  assumes "sorted low" "sorted high"
    "\<forall>x \<in> set low. \<forall>y \<in> set high. y+shift-modulus \<le> x+shift"
  shows "sorted (map (\<lambda>y. y+shift-modulus) high @ map (\<lambda>x. x+shift) low)"
proof -
  have high_sorted: "sorted (map (\<lambda>y. y+shift-modulus) high)"
    by (rule sorted_map_mono[OF assms(2)]) (auto simp: mono_on_def)
  have low_sorted: "sorted (map (\<lambda>x. x+shift) low)"
    by (rule sorted_map_mono[OF assms(1)]) (auto simp: mono_on_def)
  show ?thesis using assms(3) high_sorted low_sorted
    by (auto simp: sorted_append)
qed

lemma mahler_fractional_splice_strict:
  fixes shift right_upper gain left_upper innovation :: int
  assumes "0 < shift"
  shows "0 < min (shift * right_upper) (gain * left_upper - 2 * shift * innovation)
    \<longleftrightarrow> 0 < right_upper \<and> 2 * shift * innovation < gain * left_upper"
  using assms by (simp add: min_less_iff_conj zero_less_mult_iff)


lemma mahler_fractional_splice_floor_cutoff:
  fixes shift upper innovation :: nat
  assumes "0 < shift" "0 < upper"
  shows "innovation \<le> (upper - 1) div (2 * shift) \<longleftrightarrow>
    2 * shift * innovation < upper"
  using assms by (simp add: less_eq_div_iff_mult_less_eq mult.commute; arith)


text \<open>The rank zero denotes the full reset interval. A matched greedy
prefix advances one rank; exceeding its next digit fails immediately.\<close>

definition mahler_rank_step :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "mahler_rank_step rank boundary digit =
    (if digit < boundary then Some 0 else if digit = boundary then Some (Suc rank) else None)"

fun mahler_rank_run :: "nat option \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat option" where
  "mahler_rank_run rank [] = rank"
| "mahler_rank_run rank ((boundary,digit)#rest) =
    mahler_rank_run (case rank of None \<Rightarrow> None | Some r \<Rightarrow> mahler_rank_step r boundary digit) rest"

lemma mahler_rank_reachable:
  "mahler_rank_step r b d = Some q \<longleftrightarrow>
    (d < b \<and> q = 0) \<or> (d = b \<and> q = Suc r)"
  by (auto simp: mahler_rank_step_def)

lemma mahler_rank_run_append:
  "mahler_rank_run r (xs @ ys) = mahler_rank_run (mahler_rank_run r xs) ys"
  by (induction xs arbitrary: r) (auto split: prod.splits option.splits)

lemma mahler_rank_failure_absorbing:
  "mahler_rank_run None xs = None"
  by (induction xs) (auto split: prod.splits)

lemma mahler_rank_first_exit:
  assumes "mahler_rank_run (Some start) prefix = Some r" "boundary < digit"
  shows "mahler_rank_run (Some start) (prefix @ (boundary,digit)#rest) = None"
  using assms by (simp add: mahler_rank_run_append mahler_rank_step_def mahler_rank_failure_absorbing)

lemma mahler_monotone_cutoff_rank:
  fixes cutoff :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> cutoff i \<le> cutoff j"
    and exists: "\<exists>i. innovation \<le> cutoff i"
  shows "(LEAST i. innovation \<le> cutoff i) \<le> rank \<longleftrightarrow> innovation \<le> cutoff rank"
proof
  assume "(LEAST i. innovation \<le> cutoff i) \<le> rank"
  moreover have "innovation \<le> cutoff (LEAST i. innovation \<le> cutoff i)"
    using exists by (rule LeastI_ex)
  ultimately show "innovation \<le> cutoff rank" using mono by (meson order_trans)
next
  assume "innovation \<le> cutoff rank"
  then show "(LEAST i. innovation \<le> cutoff i) \<le> rank" by (rule Least_le)
qed


text \<open>The scaled upper endpoint has a signed intermediate value. A
nonpositive result is an empty half-open interval and stops the walk.\<close>

definition mahler_scaled_upper_step :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "mahler_scaled_upper_step depth upper digit =
    min (2 ^ Suc depth) (3 * upper - int digit * 2 ^ Suc depth)"

definition mahler_packed_upper_step :: "nat \<Rightarrow> int option \<Rightarrow> nat \<Rightarrow> int option" where
  "mahler_packed_upper_step depth upper digit =
    (case upper of None \<Rightarrow> None | Some u \<Rightarrow>
       let v = mahler_scaled_upper_step depth u digit
       in if v \<le> 0 then None else Some v)"

lemma mahler_positive_some:
  fixes x y :: int
  shows "((if x \<le> 0 then None else Some x) = Some y) \<longleftrightarrow> (y = x \<and> 0 < y)"
  by auto

lemma mahler_packed_upper_continuation:
  "mahler_packed_upper_step depth (Some upper) digit = Some next \<longleftrightarrow>
    next = min (2 ^ Suc depth) (3 * upper - int digit * 2 ^ Suc depth) \<and> 0 < next"
  by (simp only: mahler_packed_upper_step_def mahler_scaled_upper_step_def option.case Let_def mahler_positive_some)

lemma mahler_packed_upper_first_exit:
  "mahler_packed_upper_step depth (Some upper) digit = None \<longleftrightarrow>
    min (2 ^ Suc depth) (3 * upper - int digit * 2 ^ Suc depth) \<le> 0"
  by (simp only: mahler_packed_upper_step_def mahler_scaled_upper_step_def option.case Let_def; split if_splits; simp)

lemma mahler_packed_upper_refusal_persists:
  "mahler_packed_upper_step depth None digit = None"
  by (simp add: mahler_packed_upper_step_def)

lemma mahler_ranked_threshold_monotone:
  fixes gain denominator :: nat
  assumes "v \<le> w"
  shows "(gain * v - 1) div denominator \<le> (gain * w - 1) div denominator"
  by (rule div_le_mono) (use assms in \<open>simp add: diff_le_mono\<close>)


lemma mahler_greedy_scaled_step:
  fixes upper scale digit :: int
  assumes "0 < scale" "0 < upper" "upper \<le> scale"
    "3 * upper \<noteq> 2 * scale" "0 \<le> digit" "digit \<le> 1"
  defines "boundary \<equiv> if 3 * upper > 2 * scale then 1 else 0"
  shows "(digit < boundary \<longrightarrow> min (2*scale) (3*upper-digit*2*scale) = 2*scale) \<and>
    (digit = boundary \<longrightarrow> 0 < 3*upper-digit*2*scale \<and>
      min (2*scale) (3*upper-digit*2*scale) = 3*upper-digit*2*scale) \<and>
    (digit > boundary \<longrightarrow> 3*upper-digit*2*scale < 0)"
  proof -
    have digits: "digit = 0 \<or> digit = 1" using assms(5,6) by arith
    show ?thesis using assms(1-4) digits unfolding boundary_def
      by (auto simp: min_def split: if_splits; arith)
  qed

ML \<open>
  val checked = @{thms mahler_cyclic_window_unwrap mahler_cyclic_window_nowrap
    mahler_strict_shifted_window mahler_stream_merge_spec
    mahler_cyclic_row_rotation_multiplicity mahler_wrapped_row_sorted
    mahler_heap_pop_preserves_multiplicity
    mahler_heap_pop_preserves_order mahler_shifted_cyclic_interval
    mahler_wrapped_translated_runs_sorted mahler_fractional_splice_strict
    mahler_fractional_splice_floor_cutoff mahler_rank_reachable
    mahler_rank_run_append mahler_rank_failure_absorbing mahler_rank_first_exit
    mahler_monotone_cutoff_rank mahler_packed_upper_continuation
    mahler_packed_upper_first_exit mahler_packed_upper_refusal_persists
    mahler_ranked_threshold_monotone mahler_greedy_scaled_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Mahler quarter-stream proof depends on an untrusted proof";
\<close>

end
