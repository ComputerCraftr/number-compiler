theory Comma_M204_Root_Source_Bridge
  imports Comma_Symbolic_Future_Sparse_Pairs.Comma_Symbolic_Future_Sparse_Pairs
    Comma_Symbolic_Future_MDD_Mask_Literal.Comma_M204_MDD_Mask_Literal
begin

text \<open>Connect authenticated per-family root receipts to the exact source
classifier used by Sparse_Pairs. Root masks remain proposals until every
receipt is kernel-checked; the bridge is conditional on those receipts.\<close>

lemma comma_mdd_sorted_sparse_lookup_map_of:
  assumes sorted: "sorted_wrt (<) (map fst entries)"
  shows "comma_mdd_sparse_mask_lookup entries cid = comma_m204_sparse_mask entries cid"
  using sorted
proof (induction entries arbitrary: cid)
  case Nil
  then show ?case by (simp add: comma_m204_sparse_mask_def)
next
  case (Cons entry entries)
  obtain key bits where entry: "entry = (key,bits)" by (cases entry) auto
  have tail: "sorted_wrt (<) (map fst entries)"
    and greater: "\<forall>x\<in>set (map fst entries). key < x"
    using Cons.prems by (simp_all add: entry)
  show ?case
  proof (cases "cid < key")
    case True
    have absent: "cid \<notin> fst ` set entries" using greater True by auto
    have none: "map_of entries cid = None" using absent by (simp add: map_of_eq_None_iff)
    show ?thesis using True none by (simp add: entry comma_m204_sparse_mask_def)
  next
    case False
    then show ?thesis using Cons.IH[OF tail, of cid]
      by (cases "cid = key") (simp_all add: entry comma_m204_sparse_mask_def)
  qed
qed

definition comma_m204_family_root :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_m204_family_root kind a = comma_m204_candidate_roots !
    (case kind of Comma_N \<Rightarrow> a-2 | Comma_Z \<Rightarrow> 8+(a-2))"

lemma comma_m204_exact_family_roots:
  "map (comma_m204_family_root Comma_N) [2..<10] = [4815,4915,5012,5102,5197,5273,5357,5457]"
  "map (comma_m204_family_root Comma_Z) [2..<10] = [5554,5646,5738,5825,5925,6001,6101,6201]"
  by (simp_all add: comma_m204_family_root_def comma_m204_candidate_roots_def upt_rec)

definition comma_m204_root_receipts ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list) \<Rightarrow> bool" where
  "comma_m204_root_receipts masks \<longleftrightarrow>
    (\<forall>kind a. 2 \<le> a \<and> a \<le> 9 \<longrightarrow>
      sorted_wrt (<) (map fst (masks kind a)) \<and>
      (\<forall>cid phase. comma_phase_member
        (comma_mdd_sparse_mask_lookup (masks kind a) cid) phase \<longleftrightarrow>
        (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
          phase (comma_m204_family_root kind a) = Some cid)))"

lemma comma_m204_sorted_family_root_source:
  assumes digit: "2 \<le> a" "a \<le> 9"
    and sorted: "sorted_wrt (<) (map fst entries)"
    and receipt: "\<And>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup entries cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase (comma_m204_family_root kind a) = Some cid)"
    and phase: "phase < 924"
  shows "bit (comma_m204_sparse_mask entries cid) phase \<longleftrightarrow>
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
proof -
  have sparse: "comma_mdd_sparse_mask_lookup entries cid = comma_m204_sparse_mask entries cid"
    by (rule comma_mdd_sorted_sparse_lookup_map_of[OF sorted])
  have root: "comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes phase
      (comma_m204_family_root kind a) =
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase)"
    using digit comma_m204_candidate_roots_bounded(1)
    by (simp add: comma_m204_family_root_def comma_symbolic_future_class_def)
  show ?thesis using receipt[where cid=cid and phase=phase] sparse phase root
    by (simp add: comma_phase_member_def)
qed

theorem comma_m204_root_receipts_source:
  assumes receipts: "comma_m204_root_receipts masks"
    and digit: "2 \<le> a" "a \<le> 9" and phase: "phase < 924"
  shows "bit (comma_m204_sparse_mask (masks kind a) cid) phase \<longleftrightarrow>
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
proof -
  note family = receipts[unfolded comma_m204_root_receipts_def, rule_format,
    where kind=kind and a=a, OF conjI[OF digit]]
  have sorted: "sorted_wrt (<) (map fst (masks kind a))" by (rule conjunct1[OF family])
  have receipt: "\<And>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (masks kind a) cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase (comma_m204_family_root kind a) = Some cid)"
    using conjunct2[OF family] by blast
  show ?thesis by (rule comma_m204_sorted_family_root_source[OF digit sorted receipt phase])
qed

lemma comma_m204_n2_sparse_root_source_fixture:
  assumes sorted: "sorted_wrt (<) (map fst entries)"
    and receipt: "\<And>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup entries cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes phase 4815 = Some cid)"
    and phase: "phase < 924"
  shows "bit (comma_m204_sparse_mask entries cid) phase \<longleftrightarrow>
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,2,phase) = Some cid"
proof (rule comma_m204_sorted_family_root_source[OF _ _ sorted _ phase])
  show "2 \<le> (2::nat)" "(2::nat) \<le> 9" by simp_all
  fix cid phase
  show "comma_phase_member (comma_mdd_sparse_mask_lookup entries cid) phase \<longleftrightarrow>
    (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
      phase (comma_m204_family_root Comma_N 2) = Some cid)"
    using receipt[where cid=cid and phase=phase] by (simp add: comma_m204_family_root_def comma_m204_candidate_roots_def)
qed

ML \<open>
  val checked = @{thms comma_mdd_sorted_sparse_lookup_map_of comma_m204_exact_family_roots
    comma_m204_sorted_family_root_source comma_m204_root_receipts_source
    comma_m204_n2_sparse_root_source_fixture};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Root-to-source sparse mask bridge" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Root-to-source sparse mask bridge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
