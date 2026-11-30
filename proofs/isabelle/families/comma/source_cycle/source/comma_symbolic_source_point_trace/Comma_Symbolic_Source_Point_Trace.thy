theory Comma_Symbolic_Source_Point_Trace
  imports Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_Three_Decades
begin

text \<open>Each constructor records a checked actual source round. The
crossing count is the exact number of decade crossings before the first
terminal, not a search bound or a termination measure for the source.\<close>

inductive comma_source_point_trace ::
    "nat \<Rightarrow> comma_finite_position \<Rightarrow> nat \<Rightarrow> comma_decade_terminal \<Rightarrow> bool" where
  fork: "\<lbrakk>phase < 924; comma_decisive_endpoint_round phase position = Comma_Round_Fork a 0\<rbrakk>
    \<Longrightarrow> comma_source_point_trace phase position 0 (Comma_Terminal_Fork a)"
| landmine: "\<lbrakk>phase < 924; comma_decisive_endpoint_round phase position = Comma_Round_Landmine 0\<rbrakk>
    \<Longrightarrow> comma_source_point_trace phase position 0 Comma_Terminal_Landmine"
| cross: "\<lbrakk>phase < 924; x \<le> 90;
    comma_decisive_endpoint_round phase position = Comma_Round_Cross (Comma_Entry 1 1 x);
    comma_source_point_trace ((phase+1) mod 924) (Comma_Entry 1 0 x) prior_crossings terminal\<rbrakk>
    \<Longrightarrow> comma_source_point_trace phase position (Suc prior_crossings) terminal"

lemma comma_source_point_trace_phase:
  "comma_source_point_trace phase position crossings terminal \<Longrightarrow> phase < 924"
  by (erule comma_source_point_trace.cases) auto

lemma comma_source_point_trace_first_step:
  assumes "comma_source_point_trace phase position crossings terminal"
  shows "(\<exists>a. crossings=0 \<and> terminal=Comma_Terminal_Fork a \<and>
      comma_decisive_endpoint_round phase position = Comma_Round_Fork a 0) \<or>
    (crossings=0 \<and> terminal=Comma_Terminal_Landmine \<and>
      comma_decisive_endpoint_round phase position = Comma_Round_Landmine 0) \<or>
    (\<exists>x prior_crossings. x\<le>90 \<and> crossings=Suc prior_crossings \<and>
      comma_decisive_endpoint_round phase position = Comma_Round_Cross (Comma_Entry 1 1 x) \<and>
      comma_source_point_trace ((phase+1) mod 924) (Comma_Entry 1 0 x) prior_crossings terminal)"
  using assms by (cases rule: comma_source_point_trace.cases) auto

lemma comma_source_point_round_physical:
  assumes exponent: "5 \<le> p" and admitted: "comma_round_admitted position"
    and phase: "phase = p mod 924"
    and control: "comma_decisive_endpoint_round phase position = outcome"
  obtains duration endpoint where
    "comma_symbolic_round_receipt p position = (duration,endpoint,outcome)"
    "comma_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
proof -
  obtain duration endpoint result where receipt:
    "comma_symbolic_round_receipt p position = (duration,endpoint,result)"
    by (cases "comma_symbolic_round_receipt p position") auto
  have "result = outcome"
    using comma_symbolic_round_receipt_control[of p position] receipt phase control by simp
  then have exact: "comma_symbolic_round_receipt p position = (duration,endpoint,outcome)"
    using receipt by simp
  have path: "comma_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] exact by simp
  show thesis by (rule that[OF exact path])
qed


lemma comma_point_cross_receipt_terminal:
  assumes source: "comma_round_admitted source" and exponent: "5 \<le> p"
    and receipt: "comma_symbolic_round_receipt p source = (elapsed,terminal,Comma_Round_Cross successor_pos)"
  shows "terminal = successor_pos"
  using source exponent receipt
proof (induction p source arbitrary: elapsed terminal successor_pos
    rule: comma_symbolic_round_receipt.induct[case_names step])
  case (step p source)
  obtain target event where packet:
    "comma_decisive_endpoint_packet (p mod 924) source = (target,event)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  show ?case
  proof (cases event)
    case (Comma_Next successor)
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      have direct: "comma_symbolic_round_receipt p source =
          (Suc (comma_symbolic_sector_duration p source),successor,Comma_Round_Cross successor)"
        using step.prems packet Comma_Next True
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      show ?thesis using direct step.prems(3) by simp
    next
      case False
      have next_packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,Comma_Next successor)"
        using packet Comma_Next by simp
      have successor: "comma_round_admitted successor"
        using comma_symbolic_decisive_next_physical[OF step.prems(1,2) next_packet] by blast
      obtain n last outcome where tail_result:
        "comma_symbolic_round_receipt p successor = (n,last,outcome)"
        by (cases "comma_symbolic_round_receipt p successor") (auto split: prod.splits)
      have result: "comma_symbolic_round_receipt p source =
          (Suc (comma_symbolic_sector_duration p source)+n,last,outcome)"
        using step.prems packet Comma_Next False tail_result
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      have tail_cross: "comma_symbolic_round_receipt p successor = (n,terminal,Comma_Round_Cross successor_pos)"
        using step.prems(3) result tail_result by simp
      show ?thesis
        using step.IH step.prems packet Comma_Next False successor tail_cross
        by (auto simp: Let_def)
    qed
  next
    case (Comma_Fork a delta)
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  next
    case (Comma_Landmine delta)
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  next
    case Comma_Invalid
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  qed
qed


definition comma_source_trace_terminal_result :: "comma_decade_terminal \<Rightarrow> comma_round_result" where
  "comma_source_trace_terminal_result terminal = (case terminal of
    Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a 0
  | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine 0)"

theorem comma_source_point_trace_physical:
  assumes trace: "comma_source_point_trace phase position crossings terminal"
    and exponent: "5 \<le> p" and admitted: "comma_round_admitted position"
    and phase: "phase = p mod 924"
  obtains duration endpoint final_source final_duration where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (p+crossings) final_source =
      (final_duration,endpoint,comma_source_trace_terminal_result terminal)"
    "comma_literal_path duration (comma_chart_value p position) (comma_chart_value (p+crossings) endpoint)"
proof -
  have result: "\<exists>duration endpoint final_source final_duration.
      comma_round_admitted final_source \<and>
      comma_symbolic_round_receipt (p+crossings) final_source =
        (final_duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
      comma_literal_path duration (comma_chart_value p position) (comma_chart_value (p+crossings) endpoint)"
    using trace exponent admitted phase
  proof (induction arbitrary: p rule: comma_source_point_trace.induct)
    case (fork phase position a)
    obtain duration endpoint where receipt:
      "comma_symbolic_round_receipt p position = (duration,endpoint,Comma_Round_Fork a 0)"
      and path: "comma_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_physical[OF fork.prems fork.hyps(2)]) blast
    show ?case using fork.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (landmine phase position)
    obtain duration endpoint where receipt:
      "comma_symbolic_round_receipt p position = (duration,endpoint,Comma_Round_Landmine 0)"
      and path: "comma_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_physical[OF landmine.prems landmine.hyps(2)]) blast
    show ?case using landmine.prems(2) receipt path by (auto simp: comma_source_trace_terminal_result_def)
  next
    case (cross phase x position prior_crossings terminal)
    obtain first endpoint where receipt:
      "comma_symbolic_round_receipt p position = (first,endpoint,Comma_Round_Cross (Comma_Entry 1 1 x))"
      and path: "comma_literal_path first (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_physical[OF cross.prems cross.hyps(3)]) blast
    have endpoint: "endpoint = Comma_Entry 1 1 x"
      by (rule comma_point_cross_receipt_terminal[OF cross.prems(2,1) receipt])
    have head: "comma_literal_path first (comma_chart_value p position)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
      using path endpoint by (simp add: comma_chart_value_def)
    have child_admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using cross.hyps(2) by simp
    have child_phase: "(phase+1) mod 924 = Suc p mod 924"
      using mod_Suc_eq[of p 924] cross.prems(3) by simp
    obtain rest last source last_duration where source: "comma_round_admitted source"
      and last: "comma_symbolic_round_receipt (Suc p+prior_crossings) source =
        (last_duration,last,comma_source_trace_terminal_result terminal)"
      and tail: "comma_literal_path rest (comma_chart_value (Suc p) (Comma_Entry 1 0 x))
        (comma_chart_value (Suc p+prior_crossings) last)"
      using cross.IH[of "Suc p"] cross.prems(1) child_admitted child_phase by auto
    note combined = comma_literal_path_append[OF head tail]
    show ?case using source last combined by (auto simp: add_Suc_right)
  qed
  then show thesis by (auto intro: that)
qed

ML \<open>
  val checked = @{thms comma_source_point_trace.fork comma_source_point_trace.landmine
    comma_source_point_trace.cross comma_source_point_trace_phase comma_source_point_trace_first_step
    comma_source_point_round_physical comma_point_cross_receipt_terminal comma_source_point_trace_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source point trace"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
