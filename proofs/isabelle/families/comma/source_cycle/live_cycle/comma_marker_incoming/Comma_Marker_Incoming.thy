theory Comma_Marker_Incoming
  imports Comma_Marker_Scale_Bridge.Comma_Marker_Scale_Bridge
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
begin

definition comma_marker_incoming_endpoint :: "nat \<Rightarrow> comma_round_marker \<Rightarrow> nat" where
  "comma_marker_incoming_endpoint p target = (case target of
    Comma_Marker_Entry x phase \<Rightarrow> comma_chart_value (Suc p) (comma_marker_source target)
  | Comma_Marker_Boundary north a phase \<Rightarrow> comma_parent (comma_chart_value p (comma_marker_source target)))"

lemma comma_marker_actual_incoming_unique_path:
  assumes source: "source \<in> comma_marker_carrier" and exponent: "5 \<le> p"
    and phase: "p mod 924 = comma_marker_phase source"
    and edge: "target \<in> set (comma_marker_outgoing (comma_marker_phase source)
      (comma_decisive_endpoint_round (comma_marker_phase source) (comma_marker_source source)))"
  shows "\<exists>n. comma_unique_literal_path n (comma_chart_value p (comma_marker_source source))
    (comma_marker_incoming_endpoint p target)"
proof -
  note admitted = comma_marker_source_admitted[OF source]
  obtain n terminal outcome where receipt:
    "comma_symbolic_round_receipt p (comma_marker_source source) = (n,terminal,outcome)"
    by (cases "comma_symbolic_round_receipt p (comma_marker_source source)") (auto split: prod.splits)
  have control: "comma_decisive_endpoint_round (comma_marker_phase source) (comma_marker_source source) = outcome"
    using comma_symbolic_round_receipt_control[of p "comma_marker_source source"] receipt phase by simp
  have outgoing: "target \<in> set (comma_marker_outgoing (comma_marker_phase source) outcome)"
    using edge control by simp
  have unique: "comma_unique_literal_path n (comma_chart_value p (comma_marker_source source))
      (comma_chart_value p terminal)"
    using comma_symbolic_round_receipt_unique[OF exponent admitted(1)] receipt by simp
  have normalized: "(case outcome of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork a d \<Rightarrow> d=0 \<and> 2\<le>a \<and> a\<le>9
    | Comma_Round_Landmine d \<Rightarrow> d=0 | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF admitted(1,2), of "comma_marker_phase source"] control by simp
  have terminal_chart: "comma_round_admitted terminal \<and>
    (case outcome of Comma_Round_Fork a d \<Rightarrow> comma_finite_step (p mod 924) terminal = Comma_Fork a d
      | Comma_Round_Landmine d \<Rightarrow> comma_finite_step (p mod 924) terminal = Comma_Landmine d | _ \<Rightarrow> True)"
    using comma_symbolic_round_terminal_chart[OF admitted(1), of p] receipt by simp
  show ?thesis
  proof (cases target)
    case (Comma_Marker_Entry x r)
    obtain child where cross: "outcome = Comma_Round_Cross child" "child = Comma_Entry 1 1 x"
      using outgoing normalized Comma_Marker_Entry
      by (cases outcome; auto split: comma_finite_position.splits)
    have terminal: "terminal = child"
      by (rule comma_point_cross_receipt_terminal[OF admitted(1) exponent]) (use receipt cross in simp)
    have endpoint: "comma_chart_value p terminal = comma_marker_incoming_endpoint p target"
      using terminal cross Comma_Marker_Entry
      by (simp add: comma_marker_incoming_endpoint_def comma_chart_value_def)
    show ?thesis by (rule exI[where x=n]) (use unique endpoint in simp)
  next
    case (Comma_Marker_Boundary north a r)
    obtain delta where fork: "outcome = Comma_Round_Fork a delta" "delta=0"
      using outgoing normalized Comma_Marker_Boundary by (cases outcome; auto split: comma_finite_position.splits)
    have digit: "2 \<le> a" using normalized fork by simp
    have terminal_admitted: "comma_round_admitted terminal" using terminal_chart by simp
    have terminal_step: "comma_finite_step (p mod 924) terminal = Comma_Fork a delta"
      using terminal_chart fork by simp
    have child_edge: "comma_child (comma_chart_value p terminal) (comma_chart_value p (comma_marker_source target))"
      unfolding comma_terminal_chart_ordered_children[OF terminal_admitted exponent terminal_step]
      using fork(2) unfolding Comma_Marker_Boundary comma_marker_boundary_rendering[OF digit]
      by (cases north) (simp_all add: comma_near_boundary_def comma_zero_boundary_def)
    have endpoint: "comma_chart_value p terminal = comma_marker_incoming_endpoint p target"
      using comma_child_parent[OF child_edge] Comma_Marker_Boundary
      by (simp add: comma_marker_incoming_endpoint_def)
    show ?thesis by (rule exI[where x=n]) (use unique endpoint in simp)
  qed
qed

theorem comma_actual_marker_incoming_injective:
  assumes left: "left \<in> comma_marker_carrier" and right: "right \<in> comma_marker_carrier"
    and first: "target \<in> set (comma_marker_outgoing (comma_marker_phase left)
      (comma_decisive_endpoint_round (comma_marker_phase left) (comma_marker_source left)))"
    and second: "target \<in> set (comma_marker_outgoing (comma_marker_phase right)
      (comma_decisive_endpoint_round (comma_marker_phase right) (comma_marker_source right)))"
  shows "left = right"
proof -
  have phases: "comma_marker_phase left = comma_marker_phase right"
    by (rule comma_marker_incoming_same_phase[OF left right first second])
  let ?p = "comma_marker_phase left + 924"
  have left_bound: "comma_marker_phase left < 924" using comma_marker_source_admitted[OF left] by simp
  have exponent: "5 \<le> ?p" by simp
  have left_phase: "?p mod 924 = comma_marker_phase left" using left_bound by simp
  have right_phase: "?p mod 924 = comma_marker_phase right" using left_phase phases by simp
  obtain n where first_path: "comma_unique_literal_path n (comma_chart_value ?p (comma_marker_source left))
      (comma_marker_incoming_endpoint ?p target)"
    using comma_marker_actual_incoming_unique_path[OF left exponent left_phase first] by blast
  obtain m where second_path: "comma_unique_literal_path m (comma_chart_value ?p (comma_marker_source right))
      (comma_marker_incoming_endpoint ?p target)"
    using comma_marker_actual_incoming_unique_path[OF right exponent right_phase second] by blast
  show ?thesis using comma_marker_same_scale_paths_injective[OF left right exponent phases first_path second_path] by simp
qed

ML \<open>
  val checked = @{thms comma_marker_actual_incoming_unique_path comma_actual_marker_incoming_injective};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual marker incoming injection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
