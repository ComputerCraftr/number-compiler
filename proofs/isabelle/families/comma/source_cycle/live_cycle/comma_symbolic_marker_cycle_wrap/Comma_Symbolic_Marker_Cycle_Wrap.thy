theory Comma_Symbolic_Marker_Cycle_Wrap
  imports Comma_Symbolic_Marker_Trace_Walk.Comma_Symbolic_Marker_Trace_Walk
    Comma_Symbolic_Source_Live_Cycle_Batch_308.Comma_Symbolic_Source_Live_Cycle_Batch_308
begin

text \<open>The wrap trace is one of the checked source cycle receipts. The
physical marker incoming-uniqueness theorem is a separate explicit premise.\<close>

lemma comma_source_cycle_wrap_point_trace:
  "comma_source_point_trace 1 (Comma_Entry 8 0 0) 9 (Comma_Terminal_Fork 2)"
proof -
  have edge: "comma_point_cycle_step ((Comma_Z,8,1),9,2) ((Comma_N,2,10),2,7)"
    by (rule comma_source_live_cycle_batch_308(6))
  show ?thesis using edge
    by (simp add: comma_point_cycle_step_def Let_def comma_finite_initial_def)
qed

theorem comma_source_cycle_wrap_shared_fork:
  assumes subset: "S \<subseteq> comma_marker_carrier" and finite: "finite S"
    and previous: "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    and successor: "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
    and incoming: "\<And>a b z. a \<in> comma_marker_carrier \<Longrightarrow> b \<in> comma_marker_carrier \<Longrightarrow>
      comma_marker_edge a z \<Longrightarrow> comma_marker_edge b z \<Longrightarrow> a=b"
    and selected: "Comma_Marker_Boundary True 2 10 \<in> S"
  obtains parent where
    "comma_marker_walk 9 (Comma_Marker_Boundary False 8 1) parent"
    "parent \<in> S" "Comma_Marker_Boundary False 8 1 \<in> S"
    "comma_marker_edge parent (Comma_Marker_Boundary True 2 10)"
    "comma_marker_edge parent (Comma_Marker_Boundary False 2 10)"
    "Comma_Marker_Boundary False 2 10 \<notin> S"
proof -
  let ?start = "Comma_Marker_Boundary False 8 1"
  let ?north = "Comma_Marker_Boundary True 2 10"
  let ?zero = "Comma_Marker_Boundary False 2 10"
  have start: "?start \<in> comma_marker_carrier"
    by (rule comma_marker_boundary_member) simp_all
  have phase: "comma_marker_phase ?start = 1" by simp
  have position: "comma_marker_source ?start = Comma_Entry 8 0 0" by simp
  obtain parent where walk: "comma_marker_walk 9 ?start parent"
    and exits: "comma_marker_edge parent (Comma_Marker_Boundary True 2 ((1+9) mod 924))"
      "comma_marker_edge parent (Comma_Marker_Boundary False 2 ((1+9) mod 924))"
    by (rule comma_source_trace_shared_fork_parent[OF comma_source_cycle_wrap_point_trace phase position]) blast
  have north: "comma_marker_edge parent ?north" using exits(1) by simp
  have zero: "comma_marker_edge parent ?zero" using exits(2) by simp
  have parent_carrier: "parent \<in> comma_marker_carrier" by (rule comma_marker_walk_closed[OF walk start])
  obtain before where before: "before \<in> S" "comma_marker_edge before ?north"
    using previous[OF selected] by blast
  have before_carrier: "before \<in> comma_marker_carrier" using before subset by blast
  have "parent=before" by (rule incoming[OF parent_carrier before_carrier north before(2)])
  then have parent: "parent \<in> S" using before by simp
  have start_member: "?start \<in> S"
    by (rule comma_marker_walk_rewind_into_closed[OF walk start parent subset previous incoming])
  have scoped: "a=b" if "a \<in> S" "b \<in> S" "z \<in> S"
      "comma_marker_edge a z" "comma_marker_edge b z" for a b z
    by (rule incoming[OF _ _ that(4,5)]) (use that subset in auto)
  have outside: "?zero \<notin> S"
  proof (rule comma_marker_different_fork_successor_outside[where S=S and source=parent
      and selected="?north" and other="?zero"])
    show "finite S" by (rule finite)
    show "\<exists>x\<in>S. comma_marker_edge x y" if "y \<in> S" for y
      by (rule previous[OF that])
    show "\<exists>y\<in>S. comma_marker_edge x y" if "x \<in> S" for x
      by (rule successor[OF that])
    show "a=b" if "a \<in> S" "b \<in> S" "z \<in> S"
        "comma_marker_edge a z" "comma_marker_edge b z" for a b z
      by (rule scoped[OF that])
    show "parent \<in> S" "?north \<in> S" "comma_marker_edge parent ?north"
      "comma_marker_edge parent ?zero" "?north \<noteq> ?zero"
      by (rule parent, rule selected, rule north, rule zero, simp)
  qed
  show thesis by (rule that[OF walk parent start_member north zero outside])
qed

ML \<open>
  val checked = @{thms comma_source_cycle_wrap_point_trace comma_source_cycle_wrap_shared_fork};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Checked source cycle wrap fork"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
