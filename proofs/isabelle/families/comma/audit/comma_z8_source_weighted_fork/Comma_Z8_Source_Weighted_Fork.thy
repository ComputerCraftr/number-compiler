theory Comma_Z8_Source_Weighted_Fork
  imports Comma_Entry_Crossing_Prefix.Comma_Entry_Crossing_Prefix
    Comma_Source_Point_Trace_From_Summary.Comma_Source_Point_Trace_From_Summary
    Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
    Comma_Unique_Path_No_Interior_Fork.Comma_Unique_Path_No_Interior_Fork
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

text \<open>The exact source receipt and the semantic weighted path are two
certificates for the same first physical fork. The fork cannot occur inside
either unique path, so their elapsed values agree.\<close>

lemma comma_unique_paths_to_same_fork_elapsed:
  assumes first: "comma_unique_literal_path n source fork"
    and second: "comma_unique_literal_path m source fork"
    and left: "comma_child fork a" and right: "comma_child fork b" and different: "a \<noteq> b"
  shows "n = m"
proof -
  have left_path: "comma_literal_path n source fork"
    by (rule comma_unique_literal_path_literal[OF first])
  have right_path: "comma_literal_path m source fork"
    by (rule comma_unique_literal_path_literal[OF second])
  have not_less: "\<not> n < m"
  proof
    assume "n < m"
    then have "\<forall>x y. comma_child fork x \<longrightarrow> comma_child fork y \<longrightarrow> x = y"
      by (rule comma_unique_path_interior_no_fork[OF second left_path])
    then show False using left right different by blast
  qed
  have not_greater: "\<not> m < n"
  proof
    assume "m < n"
    then have "\<forall>x y. comma_child fork x \<longrightarrow> comma_child fork y \<longrightarrow> x = y"
      by (rule comma_unique_path_interior_no_fork[OF first right_path])
    then show False using left right different by blast
  qed
  show ?thesis using not_less not_greater by arith
qed

theorem comma_z8_source_receipt_weight_exact:
  fixes k :: nat
  assumes trace: "comma_source_point_trace 5 (Comma_Entry 1 0 3) 5 (Comma_Terminal_Fork 2)"
  obtains final_source endpoint final_duration weight weighted_final where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (929+924*k+5) final_source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    "comma_semantic_weighted_round (929+924*k) 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) weight weighted_final"
    "weight = comma_source_rounds_elapsed (929+924*k)
      (comma_point_round_requests 5 (Comma_Entry 1 0 3) 5)"
    "comma_chart_value (929+924*k) weighted_final =
      comma_chart_value (929+924*k+5) endpoint"
proof -
  let ?p = "929+924*k"
  let ?origin = "comma_chart_value ?p (Comma_Entry 1 0 3)"
  let ?elapsed = "comma_source_rounds_elapsed ?p
    (comma_point_round_requests 5 (Comma_Entry 1 0 3) 5)"
  let ?near = "comma_near_boundary 2 (?p+5)"
  let ?zero = "comma_zero_boundary 2 (?p+5)"
  have exponent: "5 \<le> ?p" and phase: "5 = ?p mod 924"
    and admitted: "comma_round_admitted (Comma_Entry 1 0 3)" by simp_all
  obtain final_source endpoint final_duration where raw:
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (?p+5) final_source =
      (final_duration,endpoint,comma_source_trace_terminal_result (Comma_Terminal_Fork 2))"
    "comma_unique_literal_path ?elapsed ?origin (comma_chart_value (?p+5) endpoint)"
    by (rule comma_source_trace_elapsed_exact[OF trace exponent admitted phase]) blast
  have source:
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (?p+5) final_source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    "comma_unique_literal_path ?elapsed ?origin (comma_chart_value (?p+5) endpoint)"
    using raw by (simp_all add: comma_source_trace_terminal_result_def)
  have valid: "comma_decade_admitted (Comma_Decade 5 3)" by simp
  have summary: "comma_decade_exact_summary (Comma_Decade 5 3) 5 (Comma_Terminal_Fork 2)"
    by (rule comma_entry_point_trace_exact_summary[OF trace refl valid])
  have state: "Comma_Decade 5 3 = Comma_Decade ((5+0) mod 924) 3" by simp
  obtain weight weighted_final where weighted_result:
    "comma_semantic_weighted_round ?p 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) weight weighted_final"
    using comma_decade_exact_summary_weighted
      [where r=5 and d=0 and x=3 and p="?p", OF summary valid state]
    by (simp; blast)
  have weighted_path: "comma_unique_literal_path weight ?origin (comma_chart_value ?p weighted_final)"
    by (rule comma_semantic_round_unique_literal[OF weighted_result]) (use phase exponent in simp_all)
  note weighted = weighted_result weighted_path
  have terminal_exponent: "5 \<le> ?p+5" by simp
  have terminal_valid: "comma_round_admitted endpoint"
    and terminal_step: "comma_finite_step ((?p+5) mod 924) endpoint = Comma_Fork 2 0"
    using comma_symbolic_round_terminal_chart[OF source(1), of "?p+5"] source(2) by simp_all
  have source_children: "comma_child (comma_chart_value (?p+5) endpoint) v \<longleftrightarrow>
    v = ?near \<or> v = ?zero" for v
    using comma_terminal_chart_ordered_children[OF terminal_valid terminal_exponent terminal_step, of v]
    by simp
  have weighted_step: "comma_finite_step (?p mod 924) weighted_final = Comma_Fork 2 5"
  proof -
    have fixed: "comma_finite_step (5 mod 924) weighted_final = Comma_Fork 2 5"
      using comma_semantic_weighted_round_terminal[OF weighted(1)]
      by (simp only: comma_finite_outcome.case)
    have small: "(5::nat) mod 924 = 5" by simp
    show ?thesis using fixed by (simp only: phase[symmetric] small)
  qed
  obtain target where fork:
      "comma_weighted_step (?p mod 924) weighted_final = Comma_WFork target 2 5"
    using weighted_step by (cases "comma_weighted_step (?p mod 924) weighted_final")
      (auto simp: comma_finite_step_def simp del: comma_weighted_step_def)
  have target: "target = weighted_final"
    using fork by (cases weighted_final) (auto simp: comma_weighted_step_def Let_def split: if_splits)
  have weighted_children: "comma_child (comma_chart_value ?p weighted_final) v \<longleftrightarrow>
    v = ?near \<or> v = ?zero" for v
  proof (rule comma_weighted_fork_literal_children[OF exponent])
    show "comma_weighted_step (?p mod 924) weighted_final = Comma_WFork weighted_final 2 5"
      using fork target by simp
  qed
  have common: "comma_chart_value (?p+5) endpoint = comma_chart_value ?p weighted_final"
    by (rule comma_literal_edge_unique_predecessor)
      (use source_children[of ?near] weighted_children[of ?near] in auto)
  have distinct: "?near \<noteq> ?zero"
    unfolding comma_near_boundary_def comma_zero_boundary_def
    by (rule less_imp_neq, rule diff_less) simp_all
  have elapsed: "?elapsed = weight"
    by (rule comma_unique_paths_to_same_fork_elapsed[OF source(3)])
      (use weighted(2) common source_children[of ?near] source_children[of ?zero] distinct in auto)
  show thesis by (rule that[OF source(1,2) weighted(1)]) (use elapsed common in auto)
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
  let ?p = "929+924*k"
  have exponent: "5 \<le> ?p" and phase: "5 = ?p mod 924" by simp_all
  obtain final_source endpoint final_duration total_weight weighted_final where exact:
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (?p+5) final_source =
      (final_duration,endpoint,Comma_Round_Fork 2 0)"
    "comma_semantic_weighted_round ?p 5 (Comma_Entry 1 0 3)
      (Comma_Fork_At 2 5) total_weight weighted_final"
    "total_weight = comma_source_rounds_elapsed ?p
      (comma_point_round_requests 5 (Comma_Entry 1 0 3) 5)"
    "comma_chart_value ?p weighted_final = comma_chart_value (?p+5) endpoint"
    by (rule comma_z8_source_receipt_weight_exact[where k=k, OF prefix(4)]) blast
  have weighted_path: "comma_unique_literal_path total_weight
      (comma_chart_value ?p (Comma_Entry 1 0 3)) (comma_chart_value ?p weighted_final)"
    by (rule comma_semantic_round_unique_literal[OF exact(3)]) (use phase exponent in simp_all)
  have path: "comma_literal_path total_weight
      (comma_chart_value ?p (Comma_Entry 1 0 3))
      (comma_chart_value (934+924*k) endpoint)"
    using comma_unique_literal_path_literal[OF weighted_path] exact(5)
    by (simp add: algebra_simps)
  have terminal_exponent: "5 \<le> ?p+5" by simp
  have ports: "comma_large_children (comma_sector_number endpoint) (934+924*k)
      (comma_chart_value (934+924*k) endpoint) =
      [comma_near_boundary 2 (934+924*k),comma_zero_boundary 2 (934+924*k)]"
    using comma_symbolic_round_fork_order[OF terminal_exponent exact(1,2)]
    by (simp add: algebra_simps)
  show thesis
    by (rule that[OF prefix(1-3) exact(1,2) path exact(3) weighted_path ports])

qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Z8 source prefix composed with weighted continuation"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_entry_point_trace_exact_summary comma_z8_source_receipt_weight_exact
      comma_source20_z8_fourth_crossing_weighted_continuation};
\<close>

end
