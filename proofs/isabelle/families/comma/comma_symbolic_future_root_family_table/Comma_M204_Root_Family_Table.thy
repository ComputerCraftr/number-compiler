theory Comma_M204_Root_Family_Table
  imports Comma_Symbolic_Future_Root_Source_Bridge.Comma_M204_Root_Source_Bridge
    Comma_Symbolic_Future_N2_Table_Binding.Comma_M204_N2_Table_Binding
begin

text \<open>Conditional publisher for the sixteen already-issued root receipts.
The table carries each root ID with its sorted literal sparse rows. This theory
does not regenerate masks and does not publish the graph or source outcomes.\<close>

type_synonym comma_m204_root_table = "(nat \<times> (nat \<times> nat) list) list"

definition comma_m204_family_index :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_m204_family_index kind a =
    (case kind of Comma_N \<Rightarrow> a-2 | Comma_Z \<Rightarrow> 8+(a-2))"

definition comma_m204_family_rows ::
  "comma_m204_root_table \<Rightarrow> comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "comma_m204_family_rows tables kind a = snd (tables ! comma_m204_family_index kind a)"

definition comma_m204_root_table_checked :: "comma_m204_root_table \<Rightarrow> bool" where
  "comma_m204_root_table_checked tables \<longleftrightarrow>
    length tables = 16 \<and> map fst tables = comma_m204_candidate_roots \<and>
    (\<forall>i<16. sorted_wrt (<) (map fst (snd (tables ! i))) \<and>
      (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (snd (tables ! i)) cid) phase \<longleftrightarrow>
        (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
          phase (fst (tables ! i)) = Some cid)))"

lemma comma_m204_family_index_bound:
  assumes "2 \<le> a" "a \<le> 9"
  shows "comma_m204_family_index kind a < 16"
  using assms by (cases kind) (auto simp: comma_m204_family_index_def)

lemma comma_m204_checked_family_rows_root:
  assumes checked: "comma_m204_root_table_checked tables"
    and digit: "2 \<le> a" "a \<le> 9"
  shows "fst (tables ! comma_m204_family_index kind a) = comma_m204_family_root kind a"
proof -
  have size: "length tables = 16" and roots: "map fst tables = comma_m204_candidate_roots"
    using checked by (simp_all add: comma_m204_root_table_checked_def)
  have index: "comma_m204_family_index kind a < length tables"
    using comma_m204_family_index_bound[where kind=kind, OF digit] size by simp
  have mapped: "(map fst tables) ! comma_m204_family_index kind a =
      fst (tables ! comma_m204_family_index kind a)"
    using index by (simp only: nth_map)
  have "fst (tables ! comma_m204_family_index kind a) =
      comma_m204_candidate_roots ! comma_m204_family_index kind a"
    using mapped roots by simp
  then show ?thesis by (simp add: comma_m204_family_root_def comma_m204_family_index_def)
qed

theorem comma_m204_root_table_receipts:
  assumes checked: "comma_m204_root_table_checked tables"
  shows "comma_m204_root_receipts (comma_m204_family_rows tables)"
proof (unfold comma_m204_root_receipts_def, intro allI impI)
  fix kind :: comma_boundary_kind and a :: nat
  assume digits: "2 \<le> a \<and> a \<le> 9"
  then have digit: "2 \<le> a" "a \<le> 9" by auto
  have index: "comma_m204_family_index kind a < 16"
    by (rule comma_m204_family_index_bound[OF digit])
  have entries: "\<forall>i<16. sorted_wrt (<) (map fst (snd (tables ! i))) \<and>
      (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (snd (tables ! i)) cid) phase \<longleftrightarrow>
        (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
          phase (fst (tables ! i)) = Some cid))"
    using checked by (simp add: comma_m204_root_table_checked_def)
  have selected: "sorted_wrt (<) (map fst (snd (tables ! comma_m204_family_index kind a))) \<and>
      (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup
        (snd (tables ! comma_m204_family_index kind a)) cid) phase \<longleftrightarrow>
        (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
          phase (fst (tables ! comma_m204_family_index kind a)) = Some cid))"
    using entries index by blast
  show "sorted_wrt (<) (map fst (comma_m204_family_rows tables kind a)) \<and>
    (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (comma_m204_family_rows tables kind a) cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase (comma_m204_family_root kind a) = Some cid))"
    using selected comma_m204_checked_family_rows_root[where kind=kind, OF checked digit]
    by (simp add: comma_m204_family_rows_def)
qed

theorem comma_m204_root_table_class_bit:
  assumes checked: "comma_m204_root_table_checked tables"
    and digit: "2 \<le> a" "a \<le> 9" and phase: "phase < 924"
  shows "bit (comma_m204_sparse_mask (comma_m204_family_rows tables kind a) cid) phase \<longleftrightarrow>
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
  by (rule comma_m204_root_receipts_source[OF comma_m204_root_table_receipts[OF checked] digit phase])

lemma comma_m204_n2_root_receipt_class6_smoke:
  assumes sorted: "sorted_wrt (<) (map fst entries)"
    and receipt: "\<And>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup entries cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes phase 4815 = Some cid)"
  shows "bit (comma_m204_sparse_mask entries 6) 10"
  using comma_m204_n2_sparse_root_source_fixture[where phase=10 and cid=6, OF sorted receipt]
    comma_m204_n2_table_checked_binding(1) by simp

ML \<open>
  val checked = @{thms comma_m204_checked_family_rows_root comma_m204_root_table_receipts
    comma_m204_root_table_class_bit comma_m204_n2_root_receipt_class6_smoke};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "M204 root family table" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 root family table"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
