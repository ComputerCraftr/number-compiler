theory Comma_M204_N2_Table_Binding
  imports Comma_Symbolic_Future_Class_Indexed_Wellformed.Comma_M204_Candidate_Indexed_Wellformed
    Comma_Symbolic_Future_Candidate_Binding.Comma_M204_N2_Candidate_Binding
begin

text \<open>Discharge the whole-table premise for the concrete N2 phase-class
lookups and retain the checked ordered proposed row and physical fork. This
local result does not establish global source correspondence or liveness.\<close>

theorem comma_m204_n2_table_checked_binding:
  shows "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,2,10) = Some 6"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,7,12) = Some 1653"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_Z,7,12) = Some 1"
    and "comma_m204_graph_children 6 = [1653,1]"
    and "comma_literal_path 143298005692 19999999999 6999999999963 \<and>
      comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
  using comma_m204_n2_candidate_ordered_binding[OF comma_m204_candidate_table_indexed_wellformed]
  by blast+

ML \<open>
  val checked = @{thms comma_m204_n2_table_checked_binding};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "N2 table binding used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "N2 table binding contains skipped proofs" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "N2 table binding excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
