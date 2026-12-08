theory Comma_CRT_Source20_Weighted_Fork
  imports Comma_CRT_All_Representatives.Comma_CRT_All_Representatives
    Comma_CRT_Z8_Entry_Summary.Comma_CRT_Z8_Entry_Summary
    Comma_Source_Point_Trace_From_Summary.Comma_Source_Point_Trace_From_Summary
    Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
begin

text \<open>The checked CRT summary at Entry(1,0,3) supplies a weighted continuation.
This target does not import or depend on the Z8 source-prefix proof. The
physical receipt preserves the ordered N-then-Z fork ports, and keeps the
physical path duration, continuation weight, and terminal-round receipt
duration distinct.\<close>

theorem comma_crt_source20_entry_weighted_fork_ports:
  fixes k :: nat
  obtains final_source endpoint path_duration final_duration total_weight weighted_final where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (929+924*k+5) final_source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    "comma_literal_path path_duration
      (comma_chart_value (929+924*k) (Comma_Entry 1 0 3))
      (comma_chart_value (934+924*k) endpoint)"
    "comma_semantic_weighted_round (929+924*k) 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) total_weight weighted_final"
    "comma_unique_literal_path total_weight
      (comma_chart_value (929+924*k) (Comma_Entry 1 0 3))
      (comma_chart_value (929+924*k) weighted_final)"
    "comma_large_children (comma_sector_number endpoint) (934+924*k)
      (comma_chart_value (934+924*k) endpoint) =
      [comma_near_boundary 2 (934+924*k),comma_zero_boundary 2 (934+924*k)]"
proof -
  let ?p = "929+924*k"
  let ?state = "Comma_Decade 5 3"
  have valid: "comma_decade_admitted ?state" by simp
  have source_summary: "comma_decade_exact_summary ?state 5 (Comma_Terminal_Fork 2)"
    by (rule comma_crt_entry_1_0_3_exact_summary)
  have exponent: "5 \<le> ?p" and clock: "5 = ?p mod 924" by simp_all
  have terminal_form:
    "comma_source_trace_terminal_result (Comma_Terminal_Fork 2) = Comma_Round_Fork 2 0"
    by (simp add: comma_source_trace_terminal_result_def)
  obtain source endpoint path_duration final_duration total_weight weighted_final where result:
    "comma_round_admitted source"
    "comma_symbolic_round_receipt (?p+5) source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    "comma_literal_path path_duration
      (comma_chart_value ?p (Comma_Entry 1 0 3))
      (comma_chart_value (?p+5) endpoint)"
    "comma_semantic_weighted_round ?p 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) total_weight weighted_final"
    by (rule comma_decade_exact_summary_source_point_physical_weighted
      [OF source_summary valid exponent clock])
      (simp only: terminal_form comma_summary_outcome.simps)
  have receipt:
    "comma_symbolic_round_receipt (?p+5) source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    using result(2) by simp
  have weighted:
    "comma_semantic_weighted_round ?p 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) total_weight weighted_final"
    using result(4) by simp
  have weighted_path:
    "comma_unique_literal_path total_weight
      (comma_chart_value ?p (Comma_Entry 1 0 3))
      (comma_chart_value ?p weighted_final)"
    by (rule comma_semantic_round_unique_literal[OF weighted]) simp_all
  have terminal_exp: "5 \<le> ?p+5" by simp
  have fork_exp: "?p+5 = 934+924*k" by (simp add: algebra_simps)
  have ports:
    "comma_large_children (comma_sector_number endpoint) (934+924*k)
      (comma_chart_value (934+924*k) endpoint) =
      [comma_near_boundary 2 (934+924*k),comma_zero_boundary 2 (934+924*k)]"
    using comma_symbolic_round_fork_order[OF terminal_exp result(1) receipt]
    by (simp add: fork_exp)
  have path_exact:
    "comma_literal_path path_duration
      (comma_chart_value ?p (Comma_Entry 1 0 3))
      (comma_chart_value (934+924*k) endpoint)"
    using result(3) by (simp add: fork_exp)
  show thesis
    by (rule that[OF result(1) receipt path_exact weighted
      weighted_path ports])
qed

ML \<open>
  val checked = @{thms comma_crt_source20_entry_weighted_fork_ports};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT weighted ordered fork continuation" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT weighted fork continuation used an oracle or skipped proof";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT weighted ordered fork continuation"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    checked;
\<close>

end
