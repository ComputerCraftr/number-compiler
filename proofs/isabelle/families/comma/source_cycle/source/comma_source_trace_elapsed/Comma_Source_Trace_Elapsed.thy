theory Comma_Source_Trace_Elapsed
  imports Comma_Cycle_Writer_Requests.Comma_Cycle_Writer_Requests
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
begin

fun comma_source_rounds_elapsed :: "nat \<Rightarrow> (nat \<times> comma_finite_position) list \<Rightarrow> nat" where
  "comma_source_rounds_elapsed p [] = 0"
| "comma_source_rounds_elapsed p ((phase,source)#tail) =
    fst (comma_symbolic_round_receipt p source) + comma_source_rounds_elapsed (Suc p) tail"

theorem comma_source_trace_elapsed_exact:
  assumes trace: "comma_source_point_trace phase source crossings terminal"
    and exponent: "5 \<le> p" and admitted: "comma_round_admitted source"
    and phase: "phase = p mod 924"
  obtains final_source endpoint duration where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (p+crossings) final_source =
      (duration,endpoint,comma_source_trace_terminal_result terminal)"
    "comma_unique_literal_path
      (comma_source_rounds_elapsed p (comma_point_round_requests phase source crossings))
      (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)"
proof -
  have "\<exists>final_source endpoint duration.
      comma_round_admitted final_source \<and>
      comma_symbolic_round_receipt (p+crossings) final_source =
        (duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
      comma_unique_literal_path
        (comma_source_rounds_elapsed p (comma_point_round_requests phase source crossings))
        (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)"
    using trace exponent admitted phase
  proof (induction arbitrary: p rule: comma_source_point_trace.induct)
    case (fork phase source digit)
    obtain elapsed endpoint where receipt:
      "comma_symbolic_round_receipt p source = (elapsed,endpoint,Comma_Round_Fork digit 0)"
      and path: "comma_unique_literal_path elapsed (comma_chart_value p source) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF fork.prems fork.hyps(2)]) blast
    show ?case using fork.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (landmine phase source)
    obtain elapsed endpoint where receipt:
      "comma_symbolic_round_receipt p source = (elapsed,endpoint,Comma_Round_Landmine 0)"
      and path: "comma_unique_literal_path elapsed (comma_chart_value p source) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF landmine.prems landmine.hyps(2)]) blast
    show ?case using landmine.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (cross phase offset source remaining terminal)
    obtain elapsed endpoint where receipt:
      "comma_symbolic_round_receipt p source = (elapsed,endpoint,Comma_Round_Cross (Comma_Entry 1 1 offset))"
      and path: "comma_unique_literal_path elapsed (comma_chart_value p source) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF cross.prems cross.hyps(3)]) blast
    have endpoint: "endpoint = Comma_Entry 1 1 offset"
      by (rule comma_point_cross_receipt_terminal[OF cross.prems(2,1) receipt])
    have head: "comma_unique_literal_path elapsed (comma_chart_value p source)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 offset))"
      using path endpoint by (simp add: comma_chart_value_def)
    have next_admitted: "comma_round_admitted (Comma_Entry 1 0 offset)" using cross.hyps(2) by simp
    have next_phase: "(phase+1) mod 924 = Suc p mod 924"
      using mod_Suc_eq[of p 924] cross.prems(3) by simp
    let ?tail = "comma_point_round_requests ((phase+1) mod 924) (Comma_Entry 1 0 offset) remaining"
    obtain final_source last duration where tail_admitted: "comma_round_admitted final_source"
      and final_receipt: "comma_symbolic_round_receipt (Suc p+remaining) final_source =
        (duration,last,comma_source_trace_terminal_result terminal)"
      and tail: "comma_unique_literal_path (comma_source_rounds_elapsed (Suc p) ?tail)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 offset)) (comma_chart_value (Suc p+remaining) last)"
      using cross.IH[of "Suc p"] cross.prems(1) next_admitted next_phase by auto
    note combined = comma_unique_literal_path_append[OF head tail]
    have requests: "comma_point_round_requests phase source (Suc remaining) = (phase,source) # ?tail"
      using cross.hyps(3) by simp
    have exponent_sum: "p+Suc remaining = Suc p+remaining" by simp
    show ?case
      apply (rule exI[where x=final_source], rule exI[where x=last], rule exI[where x=duration])
      using tail_admitted final_receipt combined
      by (simp only: requests comma_source_rounds_elapsed.simps receipt fst_conv exponent_sum)
  qed
  then show thesis by (auto intro: that)
qed

ML \<open>
  val checked = @{thms comma_source_trace_elapsed_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact elapsed source trace"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
