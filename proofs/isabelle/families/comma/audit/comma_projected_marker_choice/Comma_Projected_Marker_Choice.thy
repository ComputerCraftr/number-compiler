theory Comma_Projected_Marker_Choice
  imports Comma_CRT_Source_Indexed_Bridge.Comma_CRT_Source_Depth
    Comma_Physical_Depth_Marker.Comma_Physical_Depth_Marker
begin

corollary comma_projected_depth_iff_marker_live:
  fixes kind :: comma_boundary_kind
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid (kind,a,r)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = r"
  shows "comma_source_depth
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) (comma_crt_source_class summary (kind,a,r)) = None \<longleftrightarrow>
    comma_marker_live_rep (Comma_Marker_Boundary (kind=Comma_N) a r,p)"
  using comma_crt_source_depth_correspondence[OF checked valid]
    comma_physical_depth_iff_marker_live[OF checked valid exponent phase] by simp

text \<open>Selection takes place on physical children. The ordered list can
contain two legal choices, and the projection can identify dead children.\<close>

theorem comma_projected_live_fork_choice:
  fixes q :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
    and fork: "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
    and live: "comma_source_depth
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) (comma_crt_source_class summary q) = None"
  shows "\<exists>!child. child \<in> set (comma_semantic_total_children q) \<and>
    comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) (comma_crt_source_class summary child) = None"
proof -
  let ?children = "comma_semantic_total_children"
  let ?depth = "comma_source_depth
    (comma_future_ordered_children (comma_crt_source_action_children summary))
    (comma_crt_source_classes summary)"
  have survives: "\<not> comma_all_branches_terminate ?children q"
    using comma_crt_quotient_depth_termination[OF checked valid] live by simp
  have choice: "\<exists>!child. child \<in> set (?children q) \<and>
      \<not> comma_all_branches_terminate ?children child"
    by (rule comma_physical_fork_nonterminating_choice[OF checked valid fork survives])
  have child_live: "?depth (comma_crt_source_class summary child) = None \<longleftrightarrow>
      \<not> comma_all_branches_terminate ?children child"
    if child: "child \<in> set (?children q)" for child
  proof -
    have admitted: "comma_boundary_valid child"
      by (rule comma_crt_registered_ordered_child_sources(1)[OF valid checked child])
    show ?thesis using comma_crt_quotient_depth_termination[OF checked admitted] by blast
  qed
  show ?thesis using choice child_live by blast
qed

ML \<open>
  val facts = @{thms comma_projected_depth_iff_marker_live comma_projected_live_fork_choice};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Projected live choice" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted projected marker choice";
\<close>
end
