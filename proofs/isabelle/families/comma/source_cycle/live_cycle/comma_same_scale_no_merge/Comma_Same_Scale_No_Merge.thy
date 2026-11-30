theory Comma_Same_Scale_No_Merge
  imports Comma_Unique_Path_No_Interior_Fork.Comma_Unique_Path_No_Interior_Fork
begin

text \<open>Eligible values have a parent below the common scale or are children of true forks.\<close>

definition comma_same_scale_marker :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_same_scale_marker scale physical \<longleftrightarrow> scale \<le> physical \<and>
    (comma_parent physical < scale \<or>
      (\<exists>fork other. comma_child fork physical \<and> comma_child fork other \<and> physical \<noteq> other))"

lemma comma_literal_path_nondecreasing:
  assumes "comma_literal_path n source target"
  shows "source \<le> target"
  using assms
  by (induction rule: comma_literal_path.induct) (auto dest: comma_child_strict_growth)

lemma comma_literal_positive_path_parent_above_source:
  assumes path: "comma_literal_path n source target" and positive: "0 < n"
  shows "source \<le> comma_parent target"
proof -
  obtain k where n: "n = Suc k" using positive by (cases n) auto
  obtain previous where prefix: "comma_literal_path k source previous"
    and suffix: "comma_literal_path (n-k) previous target"
    using comma_literal_path_split_at[OF path, of k] n by auto
  have one: "comma_literal_path 1 previous target" using suffix n by simp
  have edge: "comma_child previous target"
    using one by (cases rule: comma_literal_path.cases) (auto elim: comma_literal_path.cases)
  show ?thesis using comma_literal_path_nondecreasing[OF prefix] comma_child_parent[OF edge] by simp
qed

lemma comma_same_scale_marker_not_inside:
  assumes unique: "comma_unique_literal_path path_length source target"
    and prefix: "comma_literal_path index source marker"
    and positive: "0 < index" and bound: "index \<le> path_length"
    and source: "scale \<le> source" and marker: "comma_same_scale_marker scale marker"
  shows False
proof -
  have cases: "comma_parent marker < scale \<or>
      (\<exists>fork other. comma_child fork marker \<and> comma_child fork other \<and> marker \<noteq> other)"
    using marker by (simp add: comma_same_scale_marker_def)
  then show False
  proof
    assume "comma_parent marker < scale"
    with comma_literal_positive_path_parent_above_source[OF prefix positive] source show False by arith
  next
    assume "\<exists>fork other. comma_child fork marker \<and> comma_child fork other \<and> marker \<noteq> other"
    then obtain fork other where branch: "comma_child fork marker" "comma_child fork other" "marker \<noteq> other" by blast
    show False by (rule comma_unique_path_excludes_internal_fork_child[OF unique prefix positive bound branch])
  qed
qed

theorem comma_same_scale_unique_paths_do_not_merge:
  assumes first: "comma_unique_literal_path n left target"
    and second: "comma_unique_literal_path m right target"
    and markers: "comma_same_scale_marker scale left" "comma_same_scale_marker scale right"
  shows "n = m \<and> left = right"
proof -
  have left: "comma_literal_path n left target" by (rule comma_unique_literal_path_literal[OF first])
  have right: "comma_literal_path m right target" by (rule comma_unique_literal_path_literal[OF second])
  have scales: "scale \<le> left" "scale \<le> right"
    using markers by (simp_all add: comma_same_scale_marker_def)
  have equal: "n = m"
  proof (rule ccontr)
    assume "n \<noteq> m"
    then consider (left_shorter) "n < m" | (right_shorter) "m < n" by arith
    then show False
    proof cases
      case left_shorter
      have prefix: "comma_literal_path (m-n) right left"
        by (rule comma_literal_paths_common_target_share_suffix[OF left right]) (use left_shorter in simp)
      show False by (rule comma_same_scale_marker_not_inside[OF second prefix _ _ scales(2) markers(1)])
        (use left_shorter in auto)
    next
      case right_shorter
      have prefix: "comma_literal_path (n-m) left right"
        by (rule comma_literal_paths_common_target_share_suffix[OF right left]) (use right_shorter in simp)
      show False by (rule comma_same_scale_marker_not_inside[OF first prefix _ _ scales(1) markers(2)])
        (use right_shorter in auto)
    qed
  qed
  have "left = right"
    using comma_literal_path_parent_iterate[OF left] comma_literal_path_parent_iterate[OF right] equal by simp
  with equal show ?thesis by simp
qed

ML \<open>
  val checked = @{thms comma_literal_path_nondecreasing comma_literal_positive_path_parent_above_source
    comma_same_scale_marker_not_inside comma_same_scale_unique_paths_do_not_merge};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Same-scale physical no-merge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
