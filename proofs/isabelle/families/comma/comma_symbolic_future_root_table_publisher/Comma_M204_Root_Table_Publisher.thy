theory Comma_M204_Root_Table_Publisher
  imports Comma_Symbolic_Future_Root_Family_Table.Comma_M204_Root_Family_Table
begin

text \<open>Kernel-only composition of sixteen independently authenticated
root receipts. The publisher accepts literal sorted rows and their exact
all-label/all-phase theorems; it does not invoke the MDD issuer or export an
artifact. A root receipt is still conditional on its own checked proof.\<close>

definition comma_m204_root_row_checked :: "nat \<times> (nat \<times> nat) list \<Rightarrow> bool" where
  "comma_m204_root_row_checked entry \<longleftrightarrow>
    sorted_wrt (<) (map fst (snd entry)) \<and>
    (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (snd entry) cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase (fst entry) = Some cid))"

lemma comma_m204_root_row_checkedI:
  assumes sorted: "sorted_wrt (<) (map fst rows)"
    and exact: "\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup rows cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase node_id = Some cid)"
  shows "comma_m204_root_row_checked (node_id,rows)"
  using sorted exact by (simp add: comma_m204_root_row_checked_def)

lemma comma_m204_root_table_checkedI:
  assumes size: "length tables = 16"
    and roots: "map fst tables = comma_m204_candidate_roots"
    and rows: "list_all comma_m204_root_row_checked tables"
  shows "comma_m204_root_table_checked tables"
proof -
  have body: "\<forall>i<16. sorted_wrt (<) (map fst (snd (tables ! i))) \<and>
    (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (snd (tables ! i)) cid) phase \<longleftrightarrow>
      (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
        phase (fst (tables ! i)) = Some cid))"
  proof (intro allI impI)
    fix i :: nat assume "i < 16"
    then have index: "i < length tables" using size by simp
    have "comma_m204_root_row_checked (tables ! i)"
      using rows nth_mem[OF index] by (auto simp: list_all_iff)
    then show "sorted_wrt (<) (map fst (snd (tables ! i))) \<and>
      (\<forall>cid phase. comma_phase_member (comma_mdd_sparse_mask_lookup (snd (tables ! i)) cid) phase \<longleftrightarrow>
        (phase < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes
          phase (fst (tables ! i)) = Some cid))"
      by (simp add: comma_m204_root_row_checked_def)
  qed
  show ?thesis using size roots body by (simp only: comma_m204_root_table_checked_def)
qed

ML_file "root_table_publisher.ML"

ML \<open>
  val result = Exn.capture (fn () => Comma_M204_Root_Table_Publisher.prepare @{context} []) ();
  val _ = (case result of
    Exn.Exn (ERROR "root table publisher requires exactly 16 receipts") => ()
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error "root table publisher accepted an empty receipt list");
  val unsorted = @{term "[(2,0),(1,0)] :: (nat \<times> nat) list"};
  val bad_sorted = Exn.capture (fn () => Comma_M204_Root_Table_Publisher.validate
    (4815,{node_id=4815,rows=unsorted,exact= @{thm TrueI}})) ();
  val _ = (case bad_sorted of
    Exn.Exn (ERROR "root receipt labels are not strictly sorted") => ()
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error "root table publisher accepted unsorted labels");
  val bad_target = Exn.capture (fn () => Comma_M204_Root_Table_Publisher.validate
    (4815,{node_id=4815,rows= @{term "[] :: (nat \<times> nat) list"},exact= @{thm TrueI}})) ();
  val _ = (case bad_target of
    Exn.Exn (ERROR "root receipt theorem has the wrong all-class/all-phase target for node 4815") => ()
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error "root table publisher accepted a foreign theorem");
  val checked = @{thms comma_m204_root_row_checkedI comma_m204_root_table_checkedI};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Root receipt composition" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Root receipt composition"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
