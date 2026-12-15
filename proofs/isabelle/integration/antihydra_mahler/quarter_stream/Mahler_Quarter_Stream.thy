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


text \<open>A finite atlas response is a clipped affine action. The integer
nonpositive sentinel records an empty strict inlet interval. A failed atlas
probe is replayed in chronological order to identify the first failure.\<close>

definition mahler_atlas_response :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "mahler_atlas_response width cap correction inlet =
    min (cap * 2^width) (3^8 * inlet - 2 * correction * 2^width)"

definition mahler_atlas_checked :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int option" where
  "mahler_atlas_checked width cap correction inlet =
    (let response = mahler_atlas_response width cap correction inlet
     in if response \<le> 0 then None else Some response)"

lemma mahler_atlas_positive_response:
  "mahler_atlas_checked width cap correction inlet = Some out \<longleftrightarrow>
    out = min (cap * 2^width) (3^8 * inlet - 2 * correction * 2^width) \<and> 0 < out"
  by (simp only: mahler_atlas_checked_def mahler_atlas_response_def Let_def mahler_positive_some)

lemma mahler_atlas_nonpositive_refusal:
  "mahler_atlas_checked width cap correction inlet = None \<longleftrightarrow>
    cap * 2^width \<le> 0 \<or> 3^8 * inlet - 2 * correction * 2^width \<le> 0"
  by (simp add: mahler_atlas_checked_def mahler_atlas_response_def min_le_iff_disj)

lemma mahler_clipped_affine_composition:
  fixes first_cap second_cap first_gain second_gain first_debt second_debt inlet :: int
  assumes "0 \<le> second_gain"
  shows "min second_cap (second_gain * min first_cap (first_gain*inlet-first_debt) - second_debt) =
    min (min second_cap (second_gain*first_cap-second_debt))
      (second_gain*first_gain*inlet - (second_gain*first_debt + second_debt))"
  using assms by (simp add: min_mult_distrib_left min_diff_distrib_left min.assoc algebra_simps)


type_synonym mahler_clipped_action = "int \<times> int \<times> int"

definition mahler_clipped_eval :: "mahler_clipped_action \<Rightarrow> int \<Rightarrow> int" where
  "mahler_clipped_eval action x =
    (case action of (gain,cap,debt) \<Rightarrow> min cap (gain*x-debt))"

definition mahler_clipped_then :: "mahler_clipped_action \<Rightarrow> mahler_clipped_action \<Rightarrow> mahler_clipped_action" where
  "mahler_clipped_then a b = (case a of (g1,c1,d1) \<Rightarrow> case b of (g2,c2,d2) \<Rightarrow>
    (g2*g1, min c2 (g2*c1-d2), g2*d1+d2))"

fun mahler_clipped_follow :: "mahler_clipped_action \<Rightarrow> mahler_clipped_action list \<Rightarrow> mahler_clipped_action" where
  "mahler_clipped_follow a [] = a"
| "mahler_clipped_follow a (b#bs) = mahler_clipped_follow (mahler_clipped_then a b) bs"

fun mahler_clipped_run :: "mahler_clipped_action list \<Rightarrow> int \<Rightarrow> int" where
  "mahler_clipped_run [] x = x"
| "mahler_clipped_run (a#as) x = mahler_clipped_run as (mahler_clipped_eval a x)"

lemma mahler_clipped_then_exact:
  assumes "0 \<le> fst b"
  shows "mahler_clipped_eval (mahler_clipped_then a b) x =
    mahler_clipped_eval b (mahler_clipped_eval a x)"
  using assms mahler_clipped_affine_composition
  by (cases a; cases b) (auto simp: mahler_clipped_eval_def mahler_clipped_then_def)

theorem mahler_clipped_follow_exact:
  assumes "\<forall>b \<in> set bs. 0 \<le> fst b"
  shows "mahler_clipped_run bs (mahler_clipped_eval a x) =
    mahler_clipped_eval (mahler_clipped_follow a bs) x"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have gain: "0 \<le> fst b" using Cons.prems by simp
  have remaining: "\<forall>b \<in> set bs. 0 \<le> fst b" using Cons.prems by simp
  show ?case using Cons.IH[OF remaining, of "mahler_clipped_then a b"]
    mahler_clipped_then_exact[OF gain, of a x] by simp
qed


lemma mahler_atlas_table_step:
  fixes cap correction :: int and i digit :: nat
  shows "mahler_clipped_then (3^i, cap, 2*correction)
      (3, 2^Suc i, int digit * 2^Suc i) =
    (3^Suc i, min (2^Suc i) (3*cap-int digit*2^Suc i),
      2*(3*correction + int digit*2^i))"
  by (simp add: mahler_clipped_then_def power_Suc algebra_simps)


lemma mahler_atlas_zero_sentinel:
  fixes cap :: int and i digit :: nat
  assumes "cap \<le> 0"
  shows "min (2^Suc i) (3*cap-int digit*2^Suc i) \<le> 0"
proof -
  have nonnegative: "0 \<le> int digit * (2::int)^Suc i" by simp
  have "3*cap-int digit*2^Suc i \<le> 0" using assms nonnegative by arith
  then show ?thesis by simp
qed


lemma mahler_clipped_run_append:
  "mahler_clipped_run (as @ bs) x = mahler_clipped_run bs (mahler_clipped_run as x)"
  by (induction as arbitrary: x) simp_all

theorem mahler_clipped_first_nonpositive:
  assumes "0 < x" "mahler_clipped_run actions x \<le> 0"
  shows "\<exists>prefix action suffix. actions = prefix @ action # suffix \<and>
    (\<forall>j \<le> length prefix. 0 < mahler_clipped_run (take j prefix) x) \<and>
    mahler_clipped_eval action (mahler_clipped_run prefix x) \<le> 0"
  using assms
proof (induction actions arbitrary: x)
  case Nil
  then show ?case by simp
next
  case (Cons a actions)
  let ?next = "mahler_clipped_eval a x"
  show ?case
  proof (cases "?next \<le> 0")
    case True
    then show ?thesis using Cons.prems by (intro exI[of _ "[]"] exI[of _ a] exI[of _ actions]) simp
  next
    case False
    have positive: "0 < ?next" using False by simp
    have final: "mahler_clipped_run actions ?next \<le> 0" using Cons.prems by simp
    obtain prefix action suffix where parts:
      "actions = prefix @ action # suffix"
      "\<forall>j \<le> length prefix. 0 < mahler_clipped_run (take j prefix) ?next"
      "mahler_clipped_eval action (mahler_clipped_run prefix ?next) \<le> 0"
      using Cons.IH[OF positive final] by blast
    have prior: "\<forall>j \<le> length (a#prefix). 0 < mahler_clipped_run (take j (a#prefix)) x"
    proof (intro allI impI)
      fix j assume bound: "j \<le> length (a#prefix)"
      show "0 < mahler_clipped_run (take j (a#prefix)) x"
      proof (cases j)
        case 0
        then show ?thesis using Cons.prems(1) by simp
      next
        case (Suc k)
        have "k \<le> length prefix" using bound Suc by simp
        then show ?thesis using parts(2) Suc by simp
      qed
    qed
    show ?thesis using parts prior
      by (intro exI[of _ "a#prefix"] exI[of _ action] exI[of _ suffix]) simp
  qed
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
    mahler_ranked_threshold_monotone mahler_greedy_scaled_step
    mahler_atlas_positive_response mahler_atlas_nonpositive_refusal
    mahler_clipped_affine_composition
    mahler_clipped_then_exact mahler_clipped_follow_exact mahler_atlas_table_step
    mahler_atlas_zero_sentinel mahler_clipped_run_append
    mahler_clipped_first_nonpositive};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Mahler quarter-stream proof depends on an untrusted proof";
\<close>

end
