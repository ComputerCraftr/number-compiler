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

lemma comma_m204_candidate_branch_4781_ordered:
  "comma_crt_mdd_node_ordered [3,4,7,11] comma_m204_candidate_nodes 4781"
  by (rule comma_crt_mdd_node_ordered_branch_intro
      [where axis=1 and children="[4756,4764,4772,4780]"])
    (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(2,3)
      comma_m204_candidate_path_branch_children in simp_all)

lemma comma_m204_candidate_branch_4772_ordered:
  "comma_crt_mdd_node_ordered [3,4,7,11] comma_m204_candidate_nodes 4772"
  by (rule comma_crt_mdd_node_ordered_branch_intro
      [where axis=2 and children="[4765,4766,4767,4768,4769,4770,4771]"])
    (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(3,4)
      comma_m204_candidate_path_branch_children in simp_all)

ML \<open>tracing "M204 candidate wellformedness: bounded branch complete"\<close>

text \<open>These local raw lookups require only the actual selected nodes,
their bounded edges and literal axis/width checks. They do not bypass the
wellformedness requirement of the public phase evaluator.\<close>

lemma comma_m204_candidate_selected_raw_paths:
  shows "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4815 = Some 6"
    and "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5273 = Some 1653"
    and "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 6001 = Some 1"
proof -
  have r4815: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4815 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4781"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=0 and children="[4748,4781,4814]" and child=4781])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(1) in simp_all)
  have r4781: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4781 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4772"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=1 and children="[4756,4764,4772,4780]" and child=4772])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(2) in simp_all)
  have r4772: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4772 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4768"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=2 and children="[4765,4766,4767,4768,4769,4770,4771]" and child=4768])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(3) in simp_all)
  have r4768: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4768 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 6"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=3 and children="[1,11,84,342,1,1,47,310,218,121,6]" and child=6])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(4) in simp_all)
  have v4815: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 6 = Some 6"
    by (rule comma_crt_mdd_eval_raw_leaf) (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(13) in simp_all)
  show "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4815 = Some 6"
    using r4815 r4781 r4772 r4768 v4815 by simp
  have r5273: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5273 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5222"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=0 and children="[5222,5255,5272]" and child=5222])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(5) in simp_all)
  have r5222: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5222 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5203"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=1 and children="[5203,5209,5216,5221]" and child=5203])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(6) in simp_all)
  have r5203: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5203 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5201"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=2 and children="[1,5198,5199,5200,1,5201,5202]" and child=5201])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(7) in simp_all)
  have r5201: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5201 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 1653"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=3 and children="[1,1653,1821,1,31,1866,1800,1734,9,1842,1]" and child=1653])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(8) in simp_all)
  have v5273: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 1653 = Some 1653"
    by (rule comma_crt_mdd_eval_raw_leaf) (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(14) in simp_all)
  show "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5273 = Some 1653"
    using r5273 r5222 r5203 r5201 v5273 by simp
  have r6001: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 6001 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5955"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=0 and children="[5955,5986,6000]" and child=5955])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(9) in simp_all)
  have r5955: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5955 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5932"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=1 and children="[5932,5940,5946,5954]" and child=5932])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(10) in simp_all)
  have r5932: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5932 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5931"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=2 and children="[5926,5927,5928,5929,5930,5931,1]" and child=5931])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(11) in simp_all)
  have r5931: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5931 =
      comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 1"
    by (rule comma_crt_mdd_eval_raw_branch [where axis=3 and children="[3973,1,4071,4013,1,1,2,31,3933,1109,4034]" and child=1])
      (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(12) in simp_all)
  have v6001: "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 1 = Some 1"
    by (rule comma_crt_mdd_eval_raw_leaf) (use comma_m204_candidate_nodes_size comma_m204_candidate_selected_nodes(15) in simp_all)
  show "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 6001 = Some 1"
    using r6001 r5955 r5932 r5931 v6001 by simp
qed
ML \<open>
  val checked = @{thms comma_m204_candidate_first_node_ordered comma_m204_candidate_branch_4768_ordered
    comma_m204_candidate_root_4815_ordered comma_m204_candidate_branch_4781_ordered
    comma_m204_candidate_branch_4772_ordered comma_m204_candidate_selected_raw_paths};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Candidate node receipts used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Candidate node receipts contain skipped proofs" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Candidate node receipts exclude retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
