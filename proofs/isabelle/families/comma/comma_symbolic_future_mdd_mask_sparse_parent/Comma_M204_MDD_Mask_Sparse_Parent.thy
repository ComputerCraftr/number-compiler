theory Comma_M204_MDD_Mask_Sparse_Parent
  imports Comma_Symbolic_Future_MDD_Mask_Literal.Comma_M204_MDD_Mask_Literal
begin

unbundle bit_operations_syntax

text \<open>One sparse map per branch. The label list must be sorted and cover
all child labels; a single parent receipt then covers every class and phase,
including classes absent from the output. Literal mask arithmetic is a
separate proof-producing conversion, never a semantic premise.\<close>

lemma comma_mdd_sparse_lookup_map:
  assumes "sorted_wrt (<) labels"
  shows "comma_mdd_sparse_mask_lookup (map (\<lambda>cid. (cid, f cid)) labels) cid =
    (if cid \<in> set labels then f cid else 0)"
  using assms
proof (induction labels)
  case Nil
  then show ?case by simp
next
  case (Cons label labels)
  have ordered: "sorted_wrt (<) labels" and larger: "\<forall>x\<in>set labels. label < x"
    using Cons.prems by simp_all
  show ?case using Cons.IH[OF ordered] larger
    by (auto simp: less_not_sym)
qed

lemma comma_mdd_branch_class_mask_zero:
  assumes zero: "\<And>child. child \<in> set children \<Longrightarrow> child_masks child cid = 0"
  shows "comma_mdd_branch_class_mask period children child_masks cid = 0"
proof -
  let ?words = "map (\<lambda>child. child_masks child cid) children"
  let ?pairs = "zip [0..<length ?words] ?words"
  have zeros: "snd entry = 0" if entry: "entry \<in> set ?pairs" for entry
  proof -
    obtain j word where pair: "entry = (j,word)" by (cases entry) auto
    have zipped: "(j,word) \<in> set ?pairs" using entry pair by simp
    have "word \<in> set ?words" by (rule set_zip_rightD[OF zipped])
    then obtain child where "child \<in> set children" "word = child_masks child cid" by auto
    then show ?thesis using zero by (simp add: pair)
  qed
  have all_zero: "\<forall>m\<in>set (map (\<lambda>(j,bits). comma_phase_mask (\<lambda>p. p mod period = j) AND bits) ?pairs). m = 0"
  proof (intro ballI)
    fix m
    assume member: "m \<in> set (map (\<lambda>(j,bits). comma_phase_mask (\<lambda>p. p mod period = j) AND bits) ?pairs)"
    then obtain entry where entry: "entry \<in> set ?pairs"
      and mapped: "m = (case entry of (j,bits) \<Rightarrow> comma_phase_mask (\<lambda>p. p mod period = j) AND bits)"
      by auto
    obtain j word where pair: "entry = (j,word)" by (cases entry) auto
    have word_zero: "word = 0" using zeros[OF entry] by (simp only: pair snd_conv)
    show "m = 0" using mapped by (simp only: pair prod.case word_zero comma_mask_and_zero)
  qed
  show ?thesis
  proof (rule bit_eqI)
    fix p
    assume "possible_bit TYPE(nat) p"
    have no_bit: "\<not> bit (comma_mask_union
      (map (\<lambda>(j,bits). comma_phase_mask (\<lambda>p. p mod period = j) AND bits) ?pairs)) p"
      unfolding comma_mask_union_bit using all_zero by (auto simp: bit_iff_odd)
    have zero_bit: "\<not> bit (0::nat) p" by (simp add: bit_iff_odd)
    show "bit (comma_mdd_branch_class_mask period children child_masks cid) p = bit (0::nat) p"
      using no_bit zero_bit by (simp only: comma_mdd_branch_class_mask_def comma_indexed_phase_union_def; blast)
  qed
qed

definition comma_mdd_sparse_parent ::
  "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> (nat \<times> nat) list) \<Rightarrow> (nat \<times> nat) list" where
  "comma_mdd_sparse_parent period children labels child_rows =
    map (\<lambda>cid. (cid, comma_mdd_branch_class_mask period children
      (\<lambda>child label. comma_mdd_sparse_mask_lookup (child_rows child) label) cid)) labels"

theorem comma_mdd_sparse_parent_exact:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and bound: "node_id < length nodes"
    and branch: "nodes ! node_id = Comma_CRT_MDD_Branch axis children"
    and sorted: "sorted_wrt (<) labels"
    and cover: "\<And>child cid. child \<in> set children \<Longrightarrow>
      cid \<in> fst ` set (child_rows child) \<Longrightarrow> cid \<in> set labels"
    and children_exact: "\<And>child cid p. child \<in> set children \<Longrightarrow>
      comma_phase_member (comma_mdd_sparse_mask_lookup (child_rows child) cid) p \<longleftrightarrow>
        (p < 924 \<and> comma_crt_mdd_eval_phase radices nodes p child = Some cid)"
  shows "comma_phase_member (comma_mdd_sparse_mask_lookup
      (comma_mdd_sparse_parent (radices ! axis) children labels child_rows) cid) p \<longleftrightarrow>
    (p < 924 \<and> comma_crt_mdd_eval_phase radices nodes p node_id = Some cid)"
proof -
  let ?child_masks = "\<lambda>child cid. comma_mdd_sparse_mask_lookup (child_rows child) cid"
  have omitted: "comma_mdd_branch_class_mask (radices ! axis) children ?child_masks cid = 0"
    if absent: "cid \<notin> set labels"
  proof (rule comma_mdd_branch_class_mask_zero)
    fix child assume child: "child \<in> set children"
    have "cid \<notin> fst ` set (child_rows child)" using cover[OF child] absent by blast
    then show "comma_mdd_sparse_mask_lookup (child_rows child) cid = 0"
      by (rule comma_mdd_sparse_mask_lookup_absent)
  qed
  have lookup: "comma_mdd_sparse_mask_lookup
      (comma_mdd_sparse_parent (radices ! axis) children labels child_rows) cid =
      comma_mdd_branch_class_mask (radices ! axis) children ?child_masks cid"
    using comma_mdd_sparse_lookup_map[where f="\<lambda>cid. comma_mdd_branch_class_mask
      (radices ! axis) children ?child_masks cid" and cid=cid, OF sorted] omitted
    by (simp add: comma_mdd_sparse_parent_def)
  show ?thesis using comma_mdd_branch_class_mask_exact[where cid=cid and p=p, OF wf bound branch children_exact]
    by (simp only: lookup)
qed

ML \<open>
  val checked = @{thms comma_mdd_sparse_lookup_map comma_mdd_branch_class_mask_zero
    comma_mdd_sparse_parent_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Sparse MDD parent assembly" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse MDD parent assembly"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
