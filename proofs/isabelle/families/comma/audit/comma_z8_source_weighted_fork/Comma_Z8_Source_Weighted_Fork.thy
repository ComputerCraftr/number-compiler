theory Comma_Z8_Source_Weighted_Fork
  imports Comma_Entry_Crossing_Prefix.Comma_Entry_Crossing_Prefix
    Comma_Source_Point_Trace_From_Summary.Comma_Source_Point_Trace_From_Summary
    Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
begin

text \<open>The checked prefix supplies the remaining physical point trace.
Decoding that trace gives the exact terminal and crossing count needed to
issue the weighted continuation. The trace is reused at the same Entry.\<close>

lemma comma_entry_control_from_decisive:
  fixes phase offset :: nat
  assumes admitted: "comma_round_admitted (Comma_Entry 1 0 offset)"
  shows "comma_decade_control (Comma_Decade phase offset) =
    comma_decade_decode phase (comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset))"
proof -
  obtain elapsed endpoint event where closed:
    "comma_round_close phase (Comma_Entry 1 0 offset) = (elapsed,endpoint,event)"
    by (cases "comma_round_close phase (Comma_Entry 1 0 offset)") auto
  have decisive: "comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset) = event"
    using comma_decisive_endpoint_round_refines_close[OF admitted] closed by simp
  show ?thesis by (simp only: comma_decade_control.simps closed decisive prod.case)
qed

lemma comma_entry_point_trace_exact_summary:
  fixes phase crossings offset :: nat and source :: comma_finite_position
    and terminal :: comma_decade_terminal
  assumes trace: "comma_source_point_trace phase source crossings terminal"
    and source: "source = Comma_Entry 1 0 offset"
    and admitted: "comma_decade_admitted (Comma_Decade phase offset)"
  shows "comma_decade_exact_summary (Comma_Decade phase offset) crossings terminal"
  using trace source admitted
proof (induction arbitrary: offset rule: comma_source_point_trace.induct)
  case (fork phase position a)
  have entry: "comma_round_admitted (Comma_Entry 1 0 offset)" using fork.prems(2) by simp
  have control: "comma_decade_control (Comma_Decade phase offset) = Comma_Decade_Fork a 0"
    using fork.hyps(2) fork.prems(1)
    by (simp only: comma_entry_control_from_decisive[OF entry] comma_decade_decode.simps)
  show ?case by (rule comma_decade_exact_summary.fork[OF control])
next
  case (landmine phase position)
  have entry: "comma_round_admitted (Comma_Entry 1 0 offset)" using landmine.prems(2) by simp
  have control: "comma_decade_control (Comma_Decade phase offset) = Comma_Decade_Landmine 0"
    using landmine.hyps(2) landmine.prems(1)
    by (simp only: comma_entry_control_from_decisive[OF entry] comma_decade_decode.simps)
  show ?case by (rule comma_decade_exact_summary.landmine[OF control])
next
  case (cross phase x position prior terminal)
  have entry: "comma_round_admitted (Comma_Entry 1 0 offset)" using cross.prems(2) by simp
  have root: "comma_decade_root_admitted (Comma_Entry 1 1 x)"
    using cross.hyps(2) by simp
  have decisive: "comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset) =
      Comma_Round_Cross (Comma_Entry 1 1 x)"
    using cross.hyps(3) cross.prems(1) by simp
  have control: "comma_decade_control (Comma_Decade phase offset) =
      Comma_Decade_Continue (Comma_Decade ((phase+1) mod 924) x)"
    by (simp only: comma_entry_control_from_decisive[OF entry] decisive
        comma_decade_decode.simps root if_True)
  have tail_summary: "comma_decade_exact_summary (Comma_Decade ((phase+1) mod 924) x) prior terminal"
    by (rule cross.IH[OF refl]) (use cross.hyps(2) in simp)
  show ?case by (rule comma_decade_exact_summary.crossing[OF control tail_summary])
qed

lemma z8_entry_weighted_fork_ports:
  fixes k :: nat
  assumes trace: "comma_source_point_trace 5 (Comma_Entry 1 0 3) 5 (Comma_Terminal_Fork 2)"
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
    by (rule comma_entry_point_trace_exact_summary[OF trace refl valid])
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

theorem comma_source20_z8_fourth_crossing_weighted_continuation:
  fixes k :: nat
  obtains start final_source endpoint path_duration final_duration
      total_weight weighted_final where
    "comma_source20_exact_query start =
      comma_chart_value (925+924*k) (Comma_Entry 8 0 0)"
    "comma_unique_literal_path (comma_source20_z8_prefix_elapsed k)
      (comma_chart_value (925+924*k) (Comma_Entry 8 0 0))
      (comma_chart_value (929+924*k) (Comma_Entry 1 0 3))"
    "comma_source20_exact_query (start+comma_source20_z8_prefix_elapsed k) =
      comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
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
  obtain start where prefix:
    "comma_source20_exact_query start = comma_chart_value (925+924*k) (Comma_Entry 8 0 0)"
    "comma_unique_literal_path (comma_source20_z8_prefix_elapsed k)
      (comma_chart_value (925+924*k) (Comma_Entry 8 0 0))
      (comma_chart_value (929+924*k) (Comma_Entry 1 0 3))"
    "comma_source20_exact_query (start+comma_source20_z8_prefix_elapsed k) =
      comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
    "comma_source_point_trace 5 (Comma_Entry 1 0 3) 5 (Comma_Terminal_Fork 2)"
    by (rule source_entry_1_0_3_prefix_receipt)
  obtain final_source endpoint path_duration final_duration total_weight weighted_final where continuation:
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
    by (rule z8_entry_weighted_fork_ports[OF prefix(4)])
  show thesis by (rule that[OF prefix(1-3) continuation])
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Z8 source prefix composed with weighted continuation"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_entry_point_trace_exact_summary comma_source20_z8_fourth_crossing_weighted_continuation};
\<close>

end
