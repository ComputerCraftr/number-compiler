theory Comma_Source20_Marker_Rejection
  imports Comma_Marker_Global_Unique.Comma_Marker_Global_Unique
    Comma_Symbolic_Marker_Cycle_Wrap.Comma_Symbolic_Marker_Cycle_Wrap
    Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
    Comma_Symbolic_Source_Cycle_Witness.Comma_Symbolic_Source_Cycle_Witness
begin

lemma comma_marker_incoming_unique:
  assumes "u \<in> comma_marker_carrier" "v \<in> comma_marker_carrier"
    "comma_marker_edge u target" "comma_marker_edge v target"
  shows "u = v"
  using assms by (auto simp: comma_marker_edge_def intro: comma_actual_marker_incoming_injective)

theorem comma_source20_actual_marker_cycle:
  obtains S where "finite S" "S \<subseteq> comma_marker_carrier"
    "Comma_Marker_Boundary True 2 10 \<in> S"
    "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge u q"
    "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge q u"
proof -
  obtain S where finite: "finite S" and subset: "S \<subseteq> comma_marker_carrier"
    and initial: "comma_marker_from_boundary (fst (hd comma_source_live_cycle_candidate)) \<in> S"
    and previous: "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge u q"
    and successor: "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge q u"
    by (rule comma_checked_point_cycle_internal_both[OF comma_source_live_cycle_checked]) blast
  have north: "Comma_Marker_Boundary True 2 10 \<in> S"
    using initial by (simp add: comma_source_live_cycle_candidate_shape(2) comma_marker_from_boundary.simps)
  show thesis by (rule that[OF finite subset north previous successor])
qed

theorem comma_source20_zero2_marker_rejected:
  "\<not> comma_literal_unbounded 20000000000"
proof -
  let ?start = "Comma_Marker_Boundary False 8 1"
  let ?north = "Comma_Marker_Boundary True 2 10"
  let ?zero = "Comma_Marker_Boundary False 2 10"
  have start_carrier: "?start \<in> comma_marker_carrier"
    by (rule comma_marker_boundary_member) simp_all
  have start_phase: "comma_marker_phase ?start = 1" by simp
  have start_position: "comma_marker_source ?start = Comma_Entry 8 0 0" by simp
  obtain parent where walk: "comma_marker_walk 9 ?start parent"
    and north: "comma_marker_edge parent ?north"
    and zero: "comma_marker_edge parent ?zero"
    by (rule comma_source_trace_shared_fork_parent
      [OF comma_source_cycle_wrap_point_trace start_phase start_position]) auto
  have carrier: "parent \<in> comma_marker_carrier"
    by (rule comma_marker_walk_closed[OF walk start_carrier])
  have north_carrier: "?north \<in> comma_marker_carrier"
    by (rule comma_marker_edge_closed[OF carrier north])
  have north_live: "comma_marker_live_rep (?north,10)"
    using north_carrier comma_source20_north_source_live
    by (simp add: comma_marker_live_rep_def comma_chart_value_def)
  have rejected: "\<not> comma_marker_live_rep (?zero,10)"
  proof
    assume zero_live: "comma_marker_live_rep (?zero,10)"
    have "?north = ?zero"
      by (rule comma_marker_live_successor_unique[OF carrier north zero north_live zero_live])
    then show False by simp
  qed
  have zero_carrier: "?zero \<in> comma_marker_carrier"
    by (rule comma_marker_edge_closed[OF carrier zero])
  show ?thesis using rejected zero_carrier
    by (simp add: comma_marker_live_rep_def comma_chart_value_def)
qed

theorem comma_source20_competing_walks:
  obtains S where "S \<subseteq> comma_marker_carrier" "Comma_Marker_Boundary True 2 10 \<in> S"
    "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge u q"
    "\<And>q. q \<in> S \<Longrightarrow> \<exists>!selected. selected \<in> S \<and> comma_marker_edge q selected"
    "\<And>q selected alternative n target p. q \<in> S \<Longrightarrow> selected \<in> S \<Longrightarrow>
      comma_marker_edge q selected \<Longrightarrow> comma_marker_edge q alternative \<Longrightarrow>
      selected \<noteq> alternative \<Longrightarrow> comma_marker_walk n alternative target \<Longrightarrow>
      \<not> comma_marker_live_rep (target,p)"
proof -
  obtain S where finite: "finite S" and subset: "S \<subseteq> comma_marker_carrier"
    and north: "Comma_Marker_Boundary True 2 10 \<in> S"
    and previous: "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge u q"
    and successor: "\<And>q. q \<in> S \<Longrightarrow> \<exists>u\<in>S. comma_marker_edge q u"
    by (rule comma_source20_actual_marker_cycle) blast
  have scope: "u = v" if "u \<in> S" "v \<in> S" "x \<in> S"
      "comma_marker_edge u x" "comma_marker_edge v x" for u v x
    using that subset by (blast intro: comma_marker_incoming_unique)
  have internal_unique: "left = right" if "q \<in> S" "left \<in> S" "right \<in> S"
      "comma_marker_edge q left" "comma_marker_edge q right" for q left right
  proof (rule comma_finite_marker_unique_internal_successor[where S=S and a=q])
    show "finite S" by (rule finite)
    show "\<exists>u\<in>S. comma_marker_edge u x" if "x \<in> S" for x
      by (rule previous[OF that])
    show "\<exists>u\<in>S. comma_marker_edge x u" if "x \<in> S" for x
      by (rule successor[OF that])
    show "a=b" if "a \<in> S" "b \<in> S" "z \<in> S"
        "comma_marker_edge a z" "comma_marker_edge b z" for a b z
      by (rule scope[OF that])
    show "q \<in> S" "left \<in> S" "right \<in> S" "comma_marker_edge q left" "comma_marker_edge q right"
      by (rule that)+
  qed
  have unique: "\<exists>!selected. selected \<in> S \<and> comma_marker_edge q selected" if "q \<in> S" for q
    using successor[OF that] internal_unique[OF that] by blast
  have rejected: "\<not> comma_marker_live_rep (target,p)"
    if admitted: "q \<in> S" "selected \<in> S"
      and edges: "comma_marker_edge q selected" "comma_marker_edge q alternative"
      and different: "selected \<noteq> alternative"
      and walk: "comma_marker_walk n alternative target"
    for q selected alternative n target p
  proof -
    have carrier: "q \<in> comma_marker_carrier" using admitted subset by blast
    have outside: "alternative \<notin> S"
    proof
      assume alternative: "alternative \<in> S"
      have "selected = alternative" by (rule internal_unique[OF admitted alternative edges])
      with different show False by contradiction
    qed
    have closed: "\<exists>u\<in>S. comma_marker_admitted_edge u x" if "x \<in> S" for x
      using previous[OF that] subset by blast
    show ?thesis
      by (rule comma_marker_exit_reachable_rejected[OF carrier admitted(1) closed edges(2) outside walk])
  qed
  show thesis by (rule that[OF subset north previous unique rejected])
qed

corollary comma_source20_reachable_competing_markers:
  obtains S where "S \<subseteq> comma_marker_carrier" "Comma_Marker_Boundary True 2 10 \<in> S"
    "\<And>q. q \<in> S \<Longrightarrow> \<exists>!selected. selected \<in> S \<and> comma_marker_edge q selected"
    "\<And>q selected alternative p. q \<in> S \<Longrightarrow> selected \<in> S \<Longrightarrow>
      comma_marker_edge q selected \<Longrightarrow> comma_marker_edge q alternative \<Longrightarrow>
      selected \<noteq> alternative \<Longrightarrow> \<not> comma_marker_live_rep (alternative,p)"
proof -
  obtain S where subset: "S \<subseteq> comma_marker_carrier"
    and north: "Comma_Marker_Boundary True 2 10 \<in> S"
    and unique: "\<And>q. q \<in> S \<Longrightarrow> \<exists>!selected. selected \<in> S \<and> comma_marker_edge q selected"
    and rejected: "\<And>q selected alternative n target p. q \<in> S \<Longrightarrow> selected \<in> S \<Longrightarrow>
      comma_marker_edge q selected \<Longrightarrow> comma_marker_edge q alternative \<Longrightarrow>
      selected \<noteq> alternative \<Longrightarrow> comma_marker_walk n alternative target \<Longrightarrow>
      \<not> comma_marker_live_rep (target,p)"
    by (rule comma_source20_competing_walks) blast
  have immediate: "\<not> comma_marker_live_rep (alternative,p)"
    if "q \<in> S" "selected \<in> S" "comma_marker_edge q selected"
      "comma_marker_edge q alternative" "selected \<noteq> alternative"
    for q selected alternative p
    by (rule rejected[OF that comma_marker_walk.zero])
  show thesis by (rule that[OF subset north]) (fact unique, fact immediate)
qed

ML \<open>
  val checked = @{thms comma_source20_actual_marker_cycle comma_source20_zero2_marker_rejected
    comma_source20_competing_walks comma_source20_reachable_competing_markers};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Actual source20 marker rejection" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source20 marker rejection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
