theory Comma_M204_Candidate_Node_Receipts
  imports Comma_Symbolic_Future_Class_Table.Comma_M204_Candidate_Table
begin

text \<open>Kernel-check selected concrete node orderedness against the
already published table, without asserting whole-table wellformedness.\<close>

ML \<open>tracing "M204 candidate wellformedness: first node start"\<close>
lemma comma_m204_candidate_first_node_ordered:
  "comma_crt_mdd_node_ordered [3,4,7,11] comma_m204_candidate_nodes 0"
  by (rule comma_crt_mdd_node_ordered_leaf_intro[where payload=0])
    (use comma_m204_candidate_nodes_size comma_m204_candidate_node_zero in simp_all)
ML \<open>tracing "M204 candidate wellformedness: first node complete; bounded branch start"\<close>

lemma comma_m204_candidate_branch_4768_ordered:
  "comma_crt_mdd_node_ordered [3,4,7,11] comma_m204_candidate_nodes 4768"
  by (rule comma_crt_mdd_node_ordered_branch_intro
      [where axis=3 and children="[1,11,84,342,1,1,47,310,218,121,6]"])
    (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(4)
      comma_m204_candidate_branch_4768_children in simp_all)

lemma comma_m204_candidate_root_4815_ordered:
  "comma_crt_mdd_node_ordered [3,4,7,11] comma_m204_candidate_nodes 4815"
  by (rule comma_crt_mdd_node_ordered_branch_intro
      [where axis=0 and children="[4748,4781,4814]"])
    (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(1,2)
      comma_m204_candidate_root_4815_children in simp_all)

ML \<open>tracing "M204 candidate wellformedness: bounded branch complete"\<close>

ML \<open>
  val checked = @{thms comma_m204_candidate_first_node_ordered comma_m204_candidate_branch_4768_ordered
    comma_m204_candidate_root_4815_ordered};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Candidate node receipts used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Candidate node receipts contain skipped proofs" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Candidate node receipts exclude retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
