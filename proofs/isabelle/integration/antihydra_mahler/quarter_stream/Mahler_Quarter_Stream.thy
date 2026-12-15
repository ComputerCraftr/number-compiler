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

ML \<open>
  val checked = @{thms mahler_cyclic_window_unwrap mahler_cyclic_window_nowrap
    mahler_strict_shifted_window mahler_stream_merge_spec
    mahler_cyclic_row_rotation_multiplicity mahler_wrapped_row_sorted
    mahler_heap_pop_preserves_multiplicity
    mahler_heap_pop_preserves_order mahler_shifted_cyclic_interval
    mahler_wrapped_translated_runs_sorted mahler_fractional_splice_strict
    mahler_fractional_splice_floor_cutoff};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Mahler quarter-stream proof depends on an untrusted proof";
\<close>

end
