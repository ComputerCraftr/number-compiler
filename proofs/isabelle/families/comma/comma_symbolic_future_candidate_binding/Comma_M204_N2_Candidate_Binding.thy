theory Comma_M204_N2_Candidate_Binding
  imports Comma_Symbolic_Future_Class_Node_Receipts.Comma_M204_Candidate_Node_Receipts
    Comma_Symbolic_Future_Candidate.Comma_M204_Rankfree_Candidate
begin

text \<open>This concrete bridge uses the checked physical N2 fork and the
checked proposed table and graph entries. Whole-table wellformedness remains
an explicit premise; no global source quotient or graph liveness is asserted.\<close>

theorem comma_m204_n2_candidate_ordered_binding:
  assumes table: "comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes"
  shows "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,2,10) = Some 6"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,7,12) = Some 1653"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_Z,7,12) = Some 1"
    and "comma_m204_graph_children 6 = [1653,1]"
    and "comma_literal_path 143298005692 19999999999 6999999999963 \<and>
      comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
  using comma_m204_candidate_n2_class_if_wellformed[OF table]
    comma_m204_graph_row_six comma_symbolic_n2_to_first_fork by blast+

text \<open>The following unconditional facts use raw local evaluations only;
they do not authorize a phase-class provider before global wellformedness.\<close>

theorem comma_m204_n2_local_path_and_order:
  shows "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 10) 4815 = Some 6"
    and "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 5273 = Some 1653"
    and "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes (\<lambda>_. 12) 6001 = Some 1"
    and "comma_m204_graph_children 6 = [1653,1]"
    and "comma_literal_path 143298005692 19999999999 6999999999963 \<and>
    comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
  using comma_m204_candidate_selected_raw_paths comma_m204_graph_row_six
    comma_symbolic_n2_to_first_fork by blast+

ML \<open>
  val checked = @{thms comma_m204_n2_candidate_ordered_binding comma_m204_n2_local_path_and_order};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "N2 candidate binding used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "N2 candidate binding contains skipped proofs" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "N2 candidate binding excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
