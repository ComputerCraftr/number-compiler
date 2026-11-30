theory Comma_Symbolic_Source_Point_Unique
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
    Comma_Symbolic_Round_Unique.Comma_Symbolic_Round_Unique
begin

lemma comma_source_point_round_unique:
  assumes exponent: "5 \<le> p" and admitted: "comma_round_admitted position"
    and phase: "phase = p mod 924"
    and control: "comma_decisive_endpoint_round phase position = outcome"
  obtains duration endpoint where
    "comma_symbolic_round_receipt p position = (duration,endpoint,outcome)"
    "comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
proof -
  obtain duration endpoint where receipt:
    "comma_symbolic_round_receipt p position = (duration,endpoint,outcome)"
    by (rule comma_source_point_round_physical[OF exponent admitted phase control]) blast
  have unique: "comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
    using comma_symbolic_round_receipt_unique[OF exponent admitted] receipt by simp
  show thesis by (rule that[OF receipt unique])
qed

theorem comma_source_point_trace_unique:
  assumes trace: "comma_source_point_trace phase position crossings terminal"
    and exponent: "5 \<le> p" and admitted: "comma_round_admitted position"
    and phase: "phase = p mod 924"
  obtains duration endpoint final_source final_duration where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (p+crossings) final_source =
      (final_duration,endpoint,comma_source_trace_terminal_result terminal)"
    "comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value (p+crossings) endpoint)"
proof -
  have result: "\<exists>duration endpoint final_source final_duration.
      comma_round_admitted final_source \<and>
      comma_symbolic_round_receipt (p+crossings) final_source =
        (final_duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
      comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value (p+crossings) endpoint)"
    using trace exponent admitted phase
  proof (induction arbitrary: p rule: comma_source_point_trace.induct)
    case (fork phase position a)
    obtain duration endpoint where receipt:
      "comma_symbolic_round_receipt p position = (duration,endpoint,Comma_Round_Fork a 0)"
      and path: "comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF fork.prems fork.hyps(2)]) blast
    show ?case using fork.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (landmine phase position)
    obtain duration endpoint where receipt:
      "comma_symbolic_round_receipt p position = (duration,endpoint,Comma_Round_Landmine 0)"
      and path: "comma_unique_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF landmine.prems landmine.hyps(2)]) blast
    show ?case using landmine.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (cross phase x position prior_crossings terminal)
    obtain first endpoint where receipt:
      "comma_symbolic_round_receipt p position = (first,endpoint,Comma_Round_Cross (Comma_Entry 1 1 x))"
      and path: "comma_unique_literal_path first (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF cross.prems cross.hyps(3)]) blast
    have endpoint: "endpoint = Comma_Entry 1 1 x"
      by (rule comma_point_cross_receipt_terminal[OF cross.prems(2,1) receipt])
    have head: "comma_unique_literal_path first (comma_chart_value p position)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
      using path endpoint by (simp add: comma_chart_value_def)
    have child_admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using cross.hyps(2) by simp
    have child_phase: "(phase+1) mod 924 = Suc p mod 924"
      using mod_Suc_eq[of p 924] cross.prems(3) by simp
    obtain rest last source last_duration where source: "comma_round_admitted source"
      and last: "comma_symbolic_round_receipt (Suc p+prior_crossings) source =
        (last_duration,last,comma_source_trace_terminal_result terminal)"
      and tail: "comma_unique_literal_path rest (comma_chart_value (Suc p) (Comma_Entry 1 0 x))
        (comma_chart_value (Suc p+prior_crossings) last)"
      using cross.IH[of "Suc p"] cross.prems(1) child_admitted child_phase by auto
    note combined = comma_unique_literal_path_append[OF head tail]
    show ?case using source last combined by (auto simp: add_Suc_right)
  qed
  then show thesis by (auto intro: that)
qed

ML \<open>
  val checked = @{thms comma_source_point_round_unique comma_source_point_trace_unique};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Unique source point trace"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
