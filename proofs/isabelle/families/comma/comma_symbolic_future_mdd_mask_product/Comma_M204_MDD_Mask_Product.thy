theory Comma_M204_MDD_Mask_Product
  imports Comma_Symbolic_Future_Mask_Leaf_Slice.Comma_M204_Mask_Leaf_Slice
    Comma_Decade_Orbit.Comma_Phase_Mask_Arithmetic
begin

text \<open>Each child supplies one mask per class. The parent intersects it
with the child's certified CRT residue mask and ORs the results. The statement
covers all class labels, including absent labels whose mask has no set bits.\<close>

definition comma_mdd_leaf_class_mask :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_mdd_leaf_class_mask label cid = (if label = cid then mask 924 else 0)"

definition comma_mdd_branch_class_mask ::
  "nat \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_mdd_branch_class_mask period children child_masks cid =
    comma_indexed_phase_union (\<lambda>j p. p mod period = j)
      (map (\<lambda>child. child_masks child cid) children)"

lemma comma_mdd_leaf_class_mask_exact:
  "comma_phase_member (comma_mdd_leaf_class_mask label cid) p \<longleftrightarrow>
    (p < 924 \<and> label = cid)"
  by (simp add: comma_mdd_leaf_class_mask_def comma_phase_member_def bit_mask_iff)

lemma comma_mdd_branch_class_mask_exact:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and bound: "node_id < length nodes"
    and branch: "nodes ! node_id = Comma_CRT_MDD_Branch axis children"
    and child_exact: "\<And>child cid p. child \<in> set children \<Longrightarrow>
      comma_phase_member (child_masks child cid) p \<longleftrightarrow>
        (p < 924 \<and> comma_crt_mdd_eval_phase radices nodes p child = Some cid)"
  shows "comma_phase_member
      (comma_mdd_branch_class_mask (radices ! axis) children child_masks cid) p \<longleftrightarrow>
    (p < 924 \<and> comma_crt_mdd_eval_phase radices nodes p node_id = Some cid)"
proof -
  note facts = comma_crt_mdd_branch_facts[OF wf bound branch]
  let ?index = "p mod (radices ! axis)"
  let ?child = "children ! ?index"
  have index: "?index < length children" using facts by simp
  have member: "?child \<in> set children" by (rule nth_mem[OF index])
  have selected: "comma_crt_mdd_eval_phase radices nodes p node_id =
      comma_crt_mdd_eval_phase radices nodes p ?child"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf bound branch, of "\<lambda>_. p"]
    by (simp add: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def wf)
  have all_children: "\<And>j. j < length children \<Longrightarrow>
      comma_phase_member (child_masks (children ! j) cid) p \<longleftrightarrow>
        (p < 924 \<and> comma_crt_mdd_eval_phase radices nodes p (children ! j) = Some cid)"
    by (rule child_exact, rule nth_mem)
  show ?thesis
    using index selected all_children
    by (auto simp: comma_mdd_branch_class_mask_def comma_indexed_phase_union_member)
qed

definition comma_m204_branch_4716_class_mask :: "nat \<Rightarrow> nat" where
  "comma_m204_branch_4716_class_mask cid =
    comma_mdd_branch_class_mask 11 [0,5,1,78,11,1,1,1,304,1,1]
      comma_mdd_leaf_class_mask cid"

theorem comma_m204_branch_4716_class_mask_exact:
  "comma_phase_member (comma_m204_branch_4716_class_mask cid) p \<longleftrightarrow>
    (p < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes p 4716 = Some cid)"
proof -
  have selected: "comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes p 4716 =
      Some ([0,5,1,78,11,1,1,1,304,1,1] ! (p mod 11))"
    using comma_m204_n2_leaf_branch_groups(1) by blast
  let ?children = "[0,5,1,78,11,1,1,1,304,1,1] :: nat list"
  let ?masks = "map (\<lambda>child. comma_mdd_leaf_class_mask child cid) ?children"
  have index: "p mod 11 < length ?children" by simp
  have mapped: "?masks ! (p mod 11) = comma_mdd_leaf_class_mask (?children ! (p mod 11)) cid"
    by (rule nth_map[OF index])
  have point: "comma_phase_member (?masks ! (p mod 11)) p \<longleftrightarrow>
      (p < 924 \<and> ?children ! (p mod 11) = cid)"
    by (simp only: mapped comma_mdd_leaf_class_mask_exact)
  have choice: "(\<exists>j<length ?children. p mod 11 = j \<and> comma_phase_member (?masks ! j) p) \<longleftrightarrow>
      comma_phase_member (?masks ! (p mod 11)) p"
    using index by blast
  have branch: "comma_phase_member (comma_m204_branch_4716_class_mask cid) p \<longleftrightarrow>
      (\<exists>j<length ?children. p mod 11 = j \<and> comma_phase_member (?masks ! j) p)"
    by (simp only: comma_m204_branch_4716_class_mask_def comma_mdd_branch_class_mask_def
      comma_indexed_phase_union_member length_map)
  show ?thesis using branch choice point by (simp only: selected option.inject; blast)
qed

lemma comma_m204_branch_4716_absent_class_zero:
  assumes "cid \<notin> set [0,5,1,78,11,1,1,1,304,1,1]"
  shows "comma_m204_branch_4716_class_mask cid = 0"
  unfolding comma_m204_branch_4716_class_mask_def comma_mdd_branch_class_mask_def
    comma_indexed_phase_union_def comma_mdd_leaf_class_mask_def
  using assms by (simp add: upt_rec)

ML \<open>
  val checked = @{thms comma_mdd_leaf_class_mask_exact comma_mdd_branch_class_mask_exact
    comma_m204_branch_4716_class_mask_exact comma_m204_branch_4716_absent_class_zero};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Exact CRT branch multi-output masks" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "CRT branch output masks"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
