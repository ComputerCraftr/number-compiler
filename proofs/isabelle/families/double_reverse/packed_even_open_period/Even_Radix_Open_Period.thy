theory Even_Radix_Open_Period
  imports Even_Radix_Open_Pair.Even_Radix_Open_Pair
begin

text \<open>An indexed, source-issued finite prefix followed by a nonempty
period.  The incoming units digit is an explicit boundary; the local rule
does not infer it from the periodic tail.  These are stream identities, not
claims about native code or an arbitrary rational producer.\<close>

definition even_period_source :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "even_period_source prefix cycle n =
    (if n < length prefix then prefix ! n
     else cycle ! ((n - length prefix) mod length cycle))"

definition even_period_output ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "even_period_output m d units prefix cycle n =
    even_open_triple m d
      (if n = 0 then units else even_period_source prefix cycle (n - 1))
      (even_period_source prefix cycle n)
      (even_period_source prefix cycle (n + 1))"

lemma even_period_source_shift:
  assumes "length prefix \<le> n"
  shows "even_period_source prefix cycle (n + length cycle) =
    even_period_source prefix cycle n"
proof -
  have shift: "n + length cycle - length prefix =
      (n - length prefix) + length cycle"
    using assms by linarith
  have lower: "\<not> n < length prefix" using assms by simp
  have shifted_lower: "\<not> n + length cycle < length prefix"
    using assms by linarith
  have index: "(n + length cycle - length prefix) mod length cycle =
      (n - length prefix) mod length cycle"
    by (subst shift) (simp only: mod_add_self2)
  show ?thesis
    unfolding even_period_source_def
    by (simp only: lower shifted_lower if_False index)
qed

lemma even_period_output_after_seam:
  assumes "length prefix + 1 \<le> n"
  shows "even_period_output m d units prefix cycle (n + length cycle) =
    even_period_output m d units prefix cycle n"
proof -
  have previous: "even_period_source prefix cycle (n + length cycle - 1) =
      even_period_source prefix cycle (n - 1)"
  proof -
    have arithmetic: "n + length cycle - 1 = (n - 1) + length cycle"
      using assms by linarith
    have previous_lower: "length prefix \<le> n - 1" using assms by linarith
    show ?thesis
      by (subst arithmetic) (rule even_period_source_shift[OF previous_lower])
  qed
  have current: "even_period_source prefix cycle (n + length cycle) =
      even_period_source prefix cycle n"
    by (rule even_period_source_shift) (use assms in linarith)
  have following: "even_period_source prefix cycle (n + length cycle + 1) =
      even_period_source prefix cycle (n + 1)"
  proof -
    have arithmetic: "n + length cycle + 1 = (n + 1) + length cycle"
      by linarith
    show ?thesis
      by (subst arithmetic) (rule even_period_source_shift, use assms in linarith)
  qed
  show ?thesis using assms previous current following
    by (simp add: even_period_output_def)
qed

lemma even_period_source_first:
  "even_period_source prefix cycle (length prefix) = cycle ! 0"
  by (simp add: even_period_source_def)

lemma even_period_source_second:
  "even_period_source prefix cycle (length prefix + 1) = cycle ! (1 mod length cycle)"
  by (simp add: even_period_source_def)

lemma even_period_source_last:
  assumes "cycle \<noteq> []"
  shows "even_period_source prefix cycle (length prefix + length cycle - 1) = last cycle"
proof -
  have positive: "0 < length cycle" using assms by simp
  have lower: "length prefix \<le> length prefix + length cycle - 1"
    using positive by linarith
  have index: "length prefix + length cycle - 1 - length prefix = length cycle - 1"
    using positive by linarith
  have small: "length cycle - 1 < length cycle" using positive by linarith
  have not_less: "\<not> length prefix + length cycle - 1 < length prefix"
    using lower by simp
  show ?thesis
    unfolding even_period_source_def
    by (simp only: not_less if_False; subst index; simp add: small assms last_conv_nth)
qed

lemma even_period_initial_seam:
  "even_period_output m d units prefix cycle (length prefix) =
    even_open_triple m d (if prefix = [] then units else last prefix)
      (cycle ! 0) (cycle ! (1 mod length cycle))"
proof (cases "prefix = []")
  case True
  then show ?thesis by (simp add: even_period_output_def even_period_source_def)
next
  case False
  have positive: "0 < length prefix" using False by simp
  have nonzero: "length prefix \<noteq> 0" using positive by simp
  have left: "even_period_source prefix cycle (length prefix - 1) = last prefix"
    using positive False by (simp add: even_period_source_def last_conv_nth)
  have current: "even_period_source prefix cycle (length prefix) = cycle ! 0"
    by (rule even_period_source_first)
  have following: "even_period_source prefix cycle (length prefix + 1) =
      cycle ! (1 mod length cycle)"
    by (rule even_period_source_second)
  show ?thesis
    by (simp only: even_period_output_def nonzero False if_False left current following)
qed

lemma even_period_wrap_seam:
  assumes "cycle \<noteq> []"
  shows "even_period_output m d units prefix cycle (length prefix + length cycle) =
    even_open_triple m d (last cycle) (cycle ! 0) (cycle ! (1 mod length cycle))"
proof -
  have positive: "0 < length cycle" using assms by simp
  have nonzero: "length prefix + length cycle \<noteq> 0" using positive by linarith
  have previous: "even_period_source prefix cycle
      (length prefix + length cycle - 1) = last cycle"
    by (rule even_period_source_last[OF assms])
  have current: "even_period_source prefix cycle (length prefix + length cycle) = cycle ! 0"
  proof -
    have shifted: "even_period_source prefix cycle (length prefix + length cycle) =
        even_period_source prefix cycle (length prefix)"
      by (rule even_period_source_shift) simp
    show ?thesis by (simp only: shifted even_period_source_first)
  qed
  have following: "even_period_source prefix cycle (length prefix + length cycle + 1) =
      cycle ! (1 mod length cycle)"
  proof -
    have arithmetic: "length prefix + length cycle + 1 =
        (length prefix + 1) + length cycle" by linarith
    have shifted: "even_period_source prefix cycle
        ((length prefix + 1) + length cycle) =
        even_period_source prefix cycle (length prefix + 1)"
      by (rule even_period_source_shift) simp
    show ?thesis
      by (subst arithmetic) (simp only: shifted even_period_source_second)
  qed
  show ?thesis
    by (simp only: even_period_output_def nonzero if_False previous current following)
qed

text \<open>The arbitrary prefix covers both a zero-length preperiod, where
the units digit is the first left boundary, and a positive preperiod.
The periodicity theorem starts after that boundary, and the wrap theorem
supplies the rephased period's final output explicitly.\<close>

ML \<open>
 val checked = @{thms even_period_source_shift even_period_output_after_seam
   even_period_source_first even_period_source_second even_period_source_last
   even_period_initial_seam even_period_wrap_seam};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
