theory Comma_Physical_Depth_Marker
  imports Comma_Physical_Fork_Choice.Comma_Physical_Fork_Choice
    Comma_Source_Depth.Comma_Source_Depth
begin

lemma comma_physical_source_depth_termination:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
  shows "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q \<noteq> None \<longleftrightarrow>
    comma_all_branches_terminate comma_semantic_total_children q"
proof (rule comma_source_depth_termination)
  show "q \<in> set comma_boundary_states" using valid by (simp add: comma_boundary_states_set)
  fix x y
  assume x: "x \<in> set comma_boundary_states" and y: "y \<in> set (comma_semantic_total_children x)"
  have valid_x: "comma_boundary_valid x" using x by (simp add: comma_boundary_states_set)
  have defined: "comma_semantic_macro_defined x"
    using comma_semantic_total_boundary_checked[OF checked valid_x]
    unfolding comma_semantic_macro_defined_def by blast
  have "comma_boundary_valid y" using comma_semantic_total_children_valid[OF defined valid_x] y by blast
  then show "y \<in> set comma_boundary_states" by (simp add: comma_boundary_states_set)
qed

theorem comma_physical_depth_iff_marker_live:
  fixes kind :: comma_boundary_kind
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid (kind,a,r)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = r"
  shows "comma_source_depth comma_semantic_total_children (set comma_boundary_states) (kind,a,r) = None \<longleftrightarrow>
    comma_marker_live_rep (Comma_Marker_Boundary (kind=Comma_N) a r,p)"
  using comma_physical_source_depth_termination[OF checked valid]
    comma_physical_survival_iff_marker_live[OF checked valid exponent phase]
  by (cases "comma_source_depth comma_semantic_total_children (set comma_boundary_states) (kind,a,r)") auto

corollary comma_depth_live_has_physical_child:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
    and live: "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q = None"
  shows "\<exists>child\<in>set (comma_semantic_total_children q).
    comma_source_depth comma_semantic_total_children (set comma_boundary_states) child = None"
proof -
  have nonterm: "\<not> comma_all_branches_terminate comma_semantic_total_children q"
    using comma_physical_source_depth_termination[OF checked valid] live by simp
  obtain child where child: "child \<in> set (comma_semantic_total_children q)"
    and nonterm_child: "\<not> comma_all_branches_terminate comma_semantic_total_children child"
    using comma_nonterminating_child[OF nonterm] by blast
  have defined: "comma_semantic_macro_defined q"
    using comma_semantic_total_boundary_checked[OF checked valid]
    unfolding comma_semantic_macro_defined_def by blast
  have valid_child: "comma_boundary_valid child"
    using comma_semantic_total_children_valid[OF defined valid] child by blast
  have "comma_source_depth comma_semantic_total_children (set comma_boundary_states) child = None"
    using comma_physical_source_depth_termination[OF checked valid_child] nonterm_child
    by (cases "comma_source_depth comma_semantic_total_children (set comma_boundary_states) child") auto
  then show ?thesis using child by blast
qed

ML \<open>
  val facts = @{thms comma_physical_source_depth_termination comma_physical_depth_iff_marker_live
    comma_depth_live_has_physical_child};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Physical depth marker" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted physical depth marker";
\<close>
end
