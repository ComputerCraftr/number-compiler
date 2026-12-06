theory Comma_Source_Cycle_Sibling
  imports Comma_Source_Cycle_Return_Replacement.Comma_Source_Cycle_Return_Replacement
    Comma_Source20_Marker_Rejection.Comma_Source20_Marker_Rejection
begin

lemma comma_checked_cycle_marker_suffix:
  assumes checked: "comma_point_cycle_trace_obligations rows"
    and index: "i + k \<le> length rows" and positive: "0 < length rows"
  shows "\<exists>n. comma_marker_walk n (comma_marker_from_boundary (fst (rows ! (i mod length rows))))
    (comma_marker_from_boundary (fst (rows ! ((i+k) mod length rows))))"
  using index
proof (induction k arbitrary: i)
  case 0
  show ?case by (auto intro: comma_marker_walk.zero)
next
  case (Suc k)
  have i: "i < length rows" using Suc.prems by simp
  obtain a b c where row: "rows ! i = (a,b,c)" by (cases "rows ! i") auto
  obtain d e f where following: "rows ! (Suc i mod length rows) = (d,e,f)"
    by (cases "rows ! (Suc i mod length rows)") auto
  have step: "comma_point_cycle_step (a,b,c) (d,e,f)"
    using checked_cycle_nth_edge[OF checked i] row following by simp
  have head: "comma_marker_walk (Suc b) (comma_marker_from_boundary a)
      (comma_marker_from_boundary d)"
    by (rule comma_point_cycle_step_marker_walk[OF step])
  obtain n where tail: "comma_marker_walk n
      (comma_marker_from_boundary (fst (rows ! (Suc i mod length rows))))
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using Suc.IH[of "Suc i"] Suc.prems by auto
  have tail': "comma_marker_walk n (comma_marker_from_boundary d)
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using tail following by simp
  have joined: "comma_marker_walk (Suc b+n)
      (comma_marker_from_boundary (fst (rows ! (i mod length rows))))
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using comma_marker_walk_append[OF head tail'] row i by simp
  show ?case using joined by (auto simp: add_Suc_right)
qed

lemma comma_marker_z_edge_has_n_sibling:
  assumes "comma_marker_edge source (Comma_Marker_Boundary False a r)"
  shows "comma_marker_edge source (Comma_Marker_Boundary True a r)"
  using assms
  by (cases "comma_decisive_endpoint_round (comma_marker_phase source)
      (comma_marker_source source)")
    (auto simp: comma_marker_edge_def split: comma_finite_position.splits)


theorem comma_checked_cycle_selected_z_rejects_n:
  assumes index: "i < length comma_source_live_cycle_candidate"
    and selected: "fst (comma_source_live_cycle_candidate !
      (Suc i mod length comma_source_live_cycle_candidate)) = (Comma_Z,a,r)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = r"
  shows "\<not> comma_literal_unbounded (comma_boundary_value (Comma_N,a,r) p)"
proof -
  let ?rows = comma_source_live_cycle_candidate
  let ?j = "Suc i mod length ?rows"
  let ?z = "Comma_Marker_Boundary False a r"
  let ?n = "Comma_Marker_Boundary True a r"
  let ?root = "Comma_Marker_Boundary True 2 10"
  have len: "0 < length ?rows" by (rule le_less_trans[OF _ index]) simp
  have j: "?j < length ?rows" using len by simp
  have start: "comma_marker_from_boundary (fst (hd ?rows)) = ?root"
    by (simp add: comma_source_live_cycle_candidate_shape(2))
  obtain T where finite: "finite T" and Tsub: "T \<subseteq> comma_marker_carrier"
    and Troot: "?root \<in> T"
    and prev: "\<And>q. q \<in> T \<Longrightarrow> \<exists>u\<in>T. comma_marker_edge u q"
    and successors: "\<And>q. q \<in> T \<Longrightarrow> \<exists>u\<in>T. comma_marker_edge q u"
    by (rule comma_source20_actual_marker_cycle) blast
  have suffix_index: "?j + (length ?rows - ?j) \<le> length ?rows" using j by simp
  obtain count where suffix: "comma_marker_walk count ?z ?root"
    using comma_checked_cycle_marker_suffix[OF comma_source_live_cycle_checked suffix_index len]
      selected start j len by (auto simp: hd_conv_nth)
  have rowstep: "comma_point_cycle_step (?rows ! i) (?rows ! ?j)"
    by (rule checked_cycle_nth_edge[OF comma_source_live_cycle_checked index])
  obtain q c digit where row: "?rows ! i = (q,c,digit)" by (cases "?rows ! i") auto
  obtain following c' digit' where row': "?rows ! ?j = (following,c',digit')"
    by (cases "?rows ! ?j") auto
  have step: "comma_point_cycle_step (q,c,digit) (following,c',digit')"
    using rowstep row row' by simp
  have valid: "comma_boundary_valid q"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have row_carrier: "comma_marker_from_boundary q \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid])
  have zrow: "comma_marker_from_boundary following = ?z" using selected row' by simp
  have walk: "comma_marker_walk (Suc c) (comma_marker_from_boundary q) ?z"
    using comma_point_cycle_step_marker_walk[OF step] zrow by simp
  obtain parent count' where prefix: "comma_marker_walk count' (comma_marker_from_boundary q) parent"
    and edge: "comma_marker_edge parent ?z"
    using comma_marker_walk_last[OF walk] by blast
  have parent_carrier: "parent \<in> comma_marker_carrier"
    by (rule comma_marker_walk_closed[OF prefix row_carrier])
  have z_carrier: "?z \<in> comma_marker_carrier" by (rule comma_marker_edge_closed[OF parent_carrier edge])
  have incoming: "x=y" if "x \<in> comma_marker_carrier" "y \<in> comma_marker_carrier"
      "comma_marker_edge x target" "comma_marker_edge y target" for x y target
    by (rule comma_marker_incoming_unique[OF that])
  have zT: "?z \<in> T"
    by (rule comma_marker_walk_rewind_into_closed[OF suffix z_carrier Troot Tsub prev incoming])
  have parentT: "parent \<in> T"
  proof -
    have "comma_marker_walk (Suc count) parent ?root" by (rule comma_marker_walk.step[OF edge suffix])
    then show ?thesis by (rule comma_marker_walk_rewind_into_closed[OF _ parent_carrier Troot Tsub prev incoming])
  qed
  have internal_incoming: "x=y" if "x \<in> T" "y \<in> T" "target \<in> T"
      "comma_marker_edge x target" "comma_marker_edge y target" for x y target
    by (rule incoming) (use that Tsub in blast)+
  have nedge: "comma_marker_edge parent ?n" by (rule comma_marker_z_edge_has_n_sibling[OF edge])
  have noutside: "?n \<notin> T"
  proof
    assume nT: "?n \<in> T"
    have "?z = ?n"
      by (rule comma_finite_marker_unique_internal_successor[OF finite prev successors internal_incoming parentT zT nT edge nedge])
    then show False by simp
  qed
  have closed: "\<exists>u\<in>T. comma_marker_admitted_edge u q" if "q \<in> T" for q
    using prev[OF that] Tsub by blast
  have nonlive: "\<not> comma_marker_live_rep (?n,p)"
    by (rule comma_marker_exit_reachable_rejected[OF parent_carrier parentT closed nedge noutside comma_marker_walk.zero])
  have ncarrier: "?n \<in> comma_marker_carrier" by (rule comma_marker_edge_closed[OF parent_carrier nedge])
  have digit: "2 \<le> a"
    using ncarrier by (auto simp: comma_marker_carrier_def)
  have decompose: "a = Suc (a-1)" using digit by arith
  have physical: "10^p + (a-1)*10^p = a*10^p"
    using decompose by (metis add.commute mult_Suc)
  show ?thesis using nonlive ncarrier exponent phase physical
    by (simp add: comma_marker_live_rep_def comma_chart_value_def comma_boundary_value_def comma_near_boundary_def)
qed

ML \<open>
  val checked = @{thms comma_checked_cycle_marker_suffix comma_marker_z_edge_has_n_sibling
    comma_checked_cycle_selected_z_rejects_n};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Cycle sibling rejection" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle sibling rejection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
