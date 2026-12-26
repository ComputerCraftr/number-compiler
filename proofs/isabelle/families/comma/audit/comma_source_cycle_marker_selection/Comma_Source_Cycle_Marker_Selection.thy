theory Comma_Source_Cycle_Marker_Selection
  imports Comma_Source_Cycle_Selection.Comma_Source_Cycle_Selection
begin

text \<open>Every ordered edge in the checked cyclic zip, including the wrap,
selects a physically unbounded marker and excludes any different live marker
at the same physical fork. Exponents remain occurrence data. This statement
uses neither a semantic totality summary nor a historical class identifier.\<close>

theorem comma_source_cycle_edge_selects_unique_live_marker:
  fixes q following :: comma_boundary_state
  assumes pair: "((q,crossings,digit),(following,next_crossings,next_digit)) \<in>
      set (zip comma_source_live_cycle_candidate
        (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
    and exponent: "5 \<le> p" and phase: "p mod 924 = snd (snd following)"
  obtains parent where
    "comma_marker_walk crossings (comma_marker_from_boundary q) parent"
    "parent \<in> comma_marker_carrier"
    "comma_marker_edge parent (comma_marker_from_boundary following)"
    "comma_literal_unbounded (comma_boundary_value following p)"
    "comma_marker_live_rep (comma_marker_from_boundary following,p)"
    "\<And>other other_p. \<lbrakk>comma_marker_edge parent other;
      comma_marker_live_rep (other,other_p)\<rbrakk> \<Longrightarrow> other = comma_marker_from_boundary following"
proof -
  let ?rows = comma_source_live_cycle_candidate
  let ?marker = "comma_marker_from_boundary following"
  have nonempty: "?rows \<noteq> []" using comma_source_live_cycle_candidate_shape(1) by auto
  have all: "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip ?rows (tl ?rows @ [hd ?rows]))"
    using comma_source_live_cycle_checked
    by (simp add: comma_point_cycle_trace_obligations_def)
  have step: "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
    using all pair by (auto simp: list_all_iff)
  have right: "(following,next_crossings,next_digit) \<in> set (tl ?rows @ [hd ?rows])"
    by (rule set_zip_rightD[OF pair])
  have tail_subset: "set (tl xs) \<subseteq> set xs" for xs :: "(comma_boundary_state \<times> nat \<times> nat) list" by (cases xs) auto
  have head_member: "hd ?rows \<in> set ?rows" by (rule hd_in_set[OF nonempty])
  have member: "(following,next_crossings,next_digit) \<in> set ?rows"
    using right tail_subset[of ?rows] head_member by auto
  have valid: "comma_boundary_valid q" and next_valid: "comma_boundary_valid following"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have source_carrier: "comma_marker_from_boundary q \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid])
  obtain parent where walk: "comma_marker_walk crossings (comma_marker_from_boundary q) parent"
    and north: "comma_marker_edge parent
      (Comma_Marker_Boundary True digit ((snd (snd q)+crossings) mod 924))"
    and zero: "comma_marker_edge parent
      (Comma_Marker_Boundary False digit ((snd (snd q)+crossings) mod 924))"
    using comma_source_trace_shared_fork_parent[OF trace
      comma_marker_from_boundary_source(1) comma_marker_from_boundary_source(2)] by blast
  have parent_carrier: "parent \<in> comma_marker_carrier"
    by (rule comma_marker_walk_closed[OF walk source_carrier])
  obtain kind a r where following: "following = (kind,a,r)" by (cases following; auto)
  have a: "a = digit" and r: "r = (snd (snd q)+crossings) mod 924"
    using step by (auto simp: comma_point_cycle_step_def Let_def following)
  have selected_edge: "comma_marker_edge parent ?marker"
    using north zero a r by (cases kind) (simp_all add: following)
  have selected_carrier: "?marker \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF next_valid])
  have unbounded: "comma_literal_unbounded (comma_boundary_value following p)"
    by (rule comma_point_cycle_trace_unbounded[OF comma_source_live_cycle_checked member exponent])
      (use phase in simp)
  have physical: "comma_chart_value p (comma_marker_source ?marker) = comma_boundary_value following p"
    using comma_chart_initial_refines_boundary[OF next_valid, of p]
      comma_marker_from_boundary_source(2)[of following] by simp
  have live: "comma_marker_live_rep (?marker,p)"
    using selected_carrier exponent phase physical unbounded
    by (simp add: comma_marker_live_rep_def comma_marker_from_boundary_source(1))
  have unique: "other = ?marker" if edge: "comma_marker_edge parent other"
      and other_live: "comma_marker_live_rep (other,other_p)" for other other_p
    by (rule comma_marker_live_successor_unique[OF parent_carrier edge selected_edge other_live live])
  show thesis by (rule that[OF walk parent_carrier selected_edge unbounded live])
    (rule unique)
qed

ML \<open>
  val checked = @{thms comma_source_cycle_edge_selects_unique_live_marker};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked source cycle physical marker selection" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source cycle physical marker selection";
\<close>
end
