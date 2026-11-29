theory Comma_Symbolic_B32_Support_Projection
  imports Comma_Symbolic_B32_Support_Union.Comma_Symbolic_B32_Support_Union
begin

unbundle bit_operations_syntax

definition comma_guarded_project_support ::
  "nat \<Rightarrow> (nat \<times> comma_guarded_decade) list \<Rightarrow> (nat \<times> comma_guarded_decade) list" where
  "comma_guarded_project_support support rows =
    filter (\<lambda>(guard,_). guard \<noteq> 0)
      (map (\<lambda>(guard,out). (guard AND support,out)) rows)"

lemma comma_guarded_project_support_point:
  "(\<exists>g. (g,out) \<in> set (comma_guarded_project_support support rows) \<and> bit g phase) =
    (bit support phase \<and> (\<exists>g. (g,out) \<in> set rows \<and> bit g phase))"
proof
  assume "\<exists>g. (g,out) \<in> set (comma_guarded_project_support support rows) \<and> bit g phase"
  then show "bit support phase \<and> (\<exists>g. (g,out) \<in> set rows \<and> bit g phase)"
    by (auto simp: comma_guarded_project_support_def bit_and_iff image_iff split: prod.splits)
next
  assume "bit support phase \<and> (\<exists>g. (g,out) \<in> set rows \<and> bit g phase)"
  then obtain g where member: "(g,out) \<in> set rows" and guard: "bit g phase" and support: "bit support phase" by blast
  have active: "bit (g AND support) phase" using guard support by (simp add: bit_and_iff)
  have nonzero: "g AND support \<noteq> 0"
  proof
    assume "g AND support = 0"
    with active show False by (simp add: bit_iff_odd)
  qed
  have "(g AND support,out) \<in> set (comma_guarded_project_support support rows)"
    using member nonzero by (auto simp: comma_guarded_project_support_def)
  with active show "\<exists>g. (g,out) \<in> set (comma_guarded_project_support support rows) \<and> bit g phase" by blast
qed

lemma comma_guarded_bad_round_full_projection:
  "comma_guarded_phase_equiv (comma_guarded_bad_round_rows program shift support)
    (comma_guarded_project_support support (comma_guarded_bad_round_rows program shift (mask 924)))"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift support) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_project_support support
      (comma_guarded_bad_round_rows program shift (mask 924))) \<and> bit g phase)"
    by (simp only: comma_guarded_project_support_point comma_guarded_bad_round_rows_point[OF phase]
      bit_mask_iff phase possible_bit_nat simp_thms)
qed

lemma comma_guarded_bad_round_superset_projection:
  assumes included: "support AND available = support"
  shows "comma_guarded_phase_equiv (comma_guarded_bad_round_rows program shift support)
    (comma_guarded_project_support support (comma_guarded_bad_round_rows program shift available))"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have available: "bit support phase \<Longrightarrow> bit available phase"
  proof -
    assume selected: "bit support phase"
    have "bit (support AND available) phase" using included selected by simp
    then show "bit available phase" by (simp add: bit_and_iff)
  qed
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift support) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_project_support support
      (comma_guarded_bad_round_rows program shift available)) \<and> bit g phase)"
    by (simp only: comma_guarded_project_support_point comma_guarded_bad_round_rows_point[OF phase])
      (use available in blast)
qed

lemma comma_guarded_project_phase_cong:
  assumes "comma_guarded_phase_equiv left right"
  shows "comma_guarded_phase_equiv (comma_guarded_project_support support left)
    (comma_guarded_project_support support right)"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have selected: "(\<exists>g. (g,out) \<in> set left \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set right \<and> bit g phase)"
    using assms phase by (auto simp: comma_guarded_phase_equiv_def)
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_project_support support left) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_project_support support right) \<and> bit g phase)"
    by (simp only: comma_guarded_project_support_point selected)
qed

lemma comma_guarded_bad_round_reuse:
  assumes included: "support AND available = support"
    and receipt: "comma_guarded_phase_equiv (comma_guarded_bad_round_rows program shift available) rows"
  shows "comma_guarded_phase_equiv (comma_guarded_bad_round_rows program shift support)
    (comma_guarded_project_support support rows)"
  using comma_guarded_bad_round_superset_projection[OF included, of program shift]
    comma_guarded_project_phase_cong[OF receipt, of support]
  by (auto simp: comma_guarded_phase_equiv_def)

lemma comma_guarded_group_source_rounds:
  "comma_guarded_phase_equiv
    (prefix @ comma_guarded_bad_round_rows program shift a @ middle @
      comma_guarded_bad_round_rows program shift b @ suffix)
    (comma_guarded_bad_round_rows program shift (a OR b) @ prefix @ middle @ suffix)"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have append: "(\<exists>g. (g,out) \<in> set (xs @ ys) \<and> bit g phase) =
    ((\<exists>g. (g,out) \<in> set xs \<and> bit g phase) \<or>
     (\<exists>g. (g,out) \<in> set ys \<and> bit g phase))" for xs ys by auto
  show "(\<exists>g. (g,out) \<in> set (prefix @ comma_guarded_bad_round_rows program shift a @
      middle @ comma_guarded_bad_round_rows program shift b @ suffix) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift (a OR b) @
      prefix @ middle @ suffix) \<and> bit g phase)"
    unfolding append comma_guarded_bad_round_rows_point[OF phase] bit_or_iff by blast
qed

ML \<open>
  val checked = @{thms comma_guarded_project_support_point comma_guarded_bad_round_full_projection
    comma_guarded_bad_round_superset_projection comma_guarded_project_phase_cong
    comma_guarded_bad_round_reuse
    comma_guarded_group_source_rounds};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source support projection"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source support projection depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source support projection contains skipped proofs" else ();
\<close>
end
