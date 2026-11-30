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

lemma comma_terminal_chart_ordered_children:
  assumes admitted: "comma_round_admitted terminal" and exponent: "5 \<le> p"
    and step: "comma_finite_step (p mod 924) terminal = Comma_Fork a delta"
  shows "comma_child (comma_chart_value p terminal) v \<longleftrightarrow>
    (v = comma_near_boundary a (p+delta) \<or> v = comma_zero_boundary a (p+delta))"
proof -
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using step by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using step terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  have sector: "comma_sector f (p+delta) (comma_chart_value p terminal)"
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
  have exp: "2 \<le> p+delta" using exponent by simp
  have chart: "comma_chart_value p terminal = comma_chart_value p (Comma_Near f delta h)"
    using terminal extent by simp
  have fork: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Fork a delta"
    using step terminal extent by simp
  have children: "comma_large_children f (p+delta) (comma_chart_value p terminal) =
      [comma_near_boundary a (p+delta), comma_zero_boundary a (p+delta)]"
    by (rule comma_near_chart_fork(3)[OF sector exp refl chart fork])
  show ?thesis using comma_large_children_complete[OF sector exp, of v] children by simp
qed

lemma comma_terminal_chart_landmine_no_child:
  assumes admitted: "comma_round_admitted terminal" and exponent: "5 \<le> p"
    and step: "comma_finite_step (p mod 924) terminal = Comma_Landmine delta"
  shows "\<nexists>v. comma_child (comma_chart_value p terminal) v"
proof -
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using step by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using step terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  have sector: "comma_sector f (p+delta) (comma_chart_value p terminal)"
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
  have exp: "2 \<le> p+delta" using exponent by simp
  have chart: "comma_chart_value p terminal = comma_chart_value p (Comma_Near f delta h)"
    using terminal extent by simp
  have landmine: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Landmine delta"
    using step terminal extent by simp
  show ?thesis by (rule comma_near_chart_landmine(2)[OF sector exp refl chart landmine])
qed

theorem comma_source_point_boundary_terminal:
  assumes boundary: "comma_boundary_valid q"
    and exponent: "5 \<le> p" and phase: "snd (snd q) = p mod 924"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q) n terminal"
  obtains duration endpoint where
    "comma_unique_literal_path duration (comma_boundary_value q p) endpoint"
    "\<And>v. comma_child endpoint v \<longleftrightarrow>
      (case terminal of Comma_Terminal_Fork a \<Rightarrow>
        v = comma_near_boundary a (p+n) \<or> v = comma_zero_boundary a (p+n)
      | Comma_Terminal_Landmine \<Rightarrow> False)"
proof -
  obtain kind digit r where q: "q = (kind,digit,r)" by (cases q; auto)
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using boundary by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)
  have initial: "comma_chart_value p (comma_finite_initial q) = comma_boundary_value q p"
    by (rule comma_chart_initial_refines_boundary[OF boundary])
  obtain duration last chart steps where chart: "comma_round_admitted chart"
    and receipt: "comma_symbolic_round_receipt (p+n) chart =
      (steps,last,comma_source_trace_terminal_result terminal)"
    and path: "comma_unique_literal_path duration (comma_boundary_value q p) (comma_chart_value (p+n) last)"
    using comma_source_point_trace_unique[OF trace exponent admitted phase] initial by metis
  have final_exp: "5 \<le> p+n" using exponent by simp
  note facts = comma_symbolic_round_terminal_chart[OF chart, of "p+n"] receipt
  have terminal_chart: "comma_round_admitted last"
    using facts by (cases terminal; simp add: comma_source_trace_terminal_result_def)
  have children: "comma_child (comma_chart_value (p+n) last) v \<longleftrightarrow>
      (case terminal of Comma_Terminal_Fork a \<Rightarrow>
        v = comma_near_boundary a (p+n) \<or> v = comma_zero_boundary a (p+n)
      | Comma_Terminal_Landmine \<Rightarrow> False)" for v
  proof (cases terminal)
    case Comma_Terminal_Landmine
    have law: "comma_finite_step ((p+n) mod 924) last = Comma_Landmine 0"
      using facts Comma_Terminal_Landmine by (simp add: comma_source_trace_terminal_result_def)
    show ?thesis using comma_terminal_chart_landmine_no_child[OF terminal_chart final_exp law]
      Comma_Terminal_Landmine by auto
  next
    case (Comma_Terminal_Fork a)
    have law: "comma_finite_step ((p+n) mod 924) last = Comma_Fork a 0"
      using facts Comma_Terminal_Fork by (simp add: comma_source_trace_terminal_result_def)
    show ?thesis using comma_terminal_chart_ordered_children[OF terminal_chart final_exp law, of v]
      Comma_Terminal_Fork by simp
  qed
  show thesis by (rule that[OF path children])
qed

ML \<open>
  val checked = @{thms comma_source_point_round_unique comma_source_point_trace_unique
    comma_terminal_chart_ordered_children comma_terminal_chart_landmine_no_child comma_source_point_boundary_terminal};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Unique source point trace"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
