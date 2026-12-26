theory Comma_Physical_Survival
  imports Comma_Ordered_Future_Literal.Comma_Ordered_Future_Literal
    Comma_Normalized_Marker_Liveness.Comma_Normalized_Marker_Liveness
begin

lemma comma_nonterminating_child:
  assumes live: "\<not> comma_all_branches_terminate children q"
  shows "\<exists>child. child \<in> set (children q) \<and> \<not> comma_all_branches_terminate children child"
proof (rule ccontr)
  assume none: "\<not> (\<exists>child. child \<in> set (children q) \<and>
    \<not> comma_all_branches_terminate children child)"
  have "comma_all_branches_terminate children q"
  proof (cases "children q = []")
    case True
    then show ?thesis by (rule comma_all_branches_terminate.terminal)
  next
    case False
    then show ?thesis by (rule comma_all_branches_terminate.branch) (use none in blast)
  qed
  with live show False by contradiction
qed

theorem comma_physical_survival_iff_marker_live:
  fixes kind :: comma_boundary_kind
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid (kind,a,r)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = r"
  shows "\<not> comma_all_branches_terminate comma_semantic_total_children (kind,a,r) \<longleftrightarrow>
    comma_marker_live_rep (Comma_Marker_Boundary (kind=Comma_N) a r,p)"
proof -
  let ?q = "(kind,a,r)"
  let ?marker = "Comma_Marker_Boundary (kind=Comma_N) a r"
  let ?live = "\<lambda>q. \<not> comma_all_branches_terminate comma_semantic_total_children q"
  have defined: "comma_semantic_macro_defined q" if "comma_boundary_valid q" for q
    using comma_semantic_total_boundary_checked[OF checked that]
    unfolding comma_semantic_macro_defined_def by blast
  have marker: "?marker \<in> comma_marker_carrier"
    using valid by (auto simp: comma_boundary_valid_def intro: comma_marker_boundary_member)
  have initial: "comma_marker_source ?marker = comma_finite_initial ?q"
    by (cases kind; simp add: comma_finite_initial_def)
  have physical_value: "comma_chart_value p (comma_marker_source ?marker) = comma_boundary_value ?q p"
    using comma_chart_initial_refines_boundary[OF valid, of p] initial by simp
  have marker_live: "comma_marker_live_rep (?marker,p) \<longleftrightarrow>
      comma_literal_unbounded (comma_boundary_value ?q p)"
    using marker exponent phase physical_value by (simp add: comma_marker_live_rep_def)
  show ?thesis
  proof
    assume live: "?live ?q"
    have survivor: "\<exists>child. child \<in> set (comma_semantic_total_children q) \<and> ?live child"
      if "comma_boundary_valid q" "?live q" for q
      by (rule comma_nonterminating_child[OF that(2)])
    have prefixes: "\<exists>weight\<ge>n. \<exists>target. comma_literal_path weight (comma_boundary_value ?q p) target" for n
      by (rule comma_semantic_survivor_literal_prefix[where live = "?live", OF _ survivor valid live exponent])
        (use defined phase in auto)
    have "comma_literal_unbounded (comma_boundary_value ?q p)"
      unfolding comma_literal_unbounded_def using prefixes by blast
    then show "comma_marker_live_rep (?marker,p)" using marker_live by simp
  next
    assume marker_live': "comma_marker_live_rep (?marker,p)"
    have unbounded: "comma_literal_unbounded (comma_boundary_value ?q p)"
      using marker_live marker_live' by simp
    have clock: "p mod 924 = snd (snd ?q)" by (simp only: phase snd_conv)
    show "?live ?q"
    proof
      assume finite_tree: "comma_all_branches_terminate comma_semantic_total_children ?q"
      have no_path: "\<not> (\<exists>path :: nat \<Rightarrow> nat. path 0 = comma_boundary_value ?q p \<and>
        (\<forall>j. comma_child (path j) (path (Suc j))))"
      proof (rule comma_semantic_terminating_no_infinite_literal_path[OF _ finite_tree valid exponent clock])
        fix state
        assume "comma_boundary_valid state"
        then show "comma_semantic_macro_defined state" by (rule defined)
      qed
      show False using no_path comma_literal_unbounded_infinite_path[OF unbounded] by contradiction
    qed
  qed
qed

ML \<open>
  val checked = @{thms comma_nonterminating_child comma_physical_survival_iff_marker_live};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Comma source proof";
\<close>
end
