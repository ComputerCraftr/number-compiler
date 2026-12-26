theory Comma_Physical_Fork_Choice
  imports Comma_Marker_Global_Unique.Comma_Marker_Global_Unique
    Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
    Comma_Physical_Survival
    Comma_Boundary_Fork_Trace.Comma_Boundary_Fork_Trace
begin

text \<open>The source trace identifies a physical fork before any quotient is
applied. Both ordered successors remain legal even when neither is live.
This result neither identifies historical class numbers nor infers that a
live child exists. In particular, a quotient may alias two dead children.\<close>

theorem comma_physical_fork_at_most_one_live:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    and fork: "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
  obtains parent where
    "comma_semantic_total_children q =
      [(Comma_N,digit,(snd (snd q)+crossings) mod 924),
       (Comma_Z,digit,(snd (snd q)+crossings) mod 924)]"
    "comma_marker_walk crossings (comma_marker_from_boundary q) parent"
    "parent \<in> comma_marker_carrier"
    "comma_marker_edge parent (Comma_Marker_Boundary True digit ((snd (snd q)+crossings) mod 924))"
    "comma_marker_edge parent (Comma_Marker_Boundary False digit ((snd (snd q)+crossings) mod 924))"
    "Comma_Marker_Boundary True digit ((snd (snd q)+crossings) mod 924) \<in> comma_marker_carrier"
    "Comma_Marker_Boundary False digit ((snd (snd q)+crossings) mod 924) \<in> comma_marker_carrier"
    "\<forall>p p'. \<not> (comma_marker_live_rep
      (Comma_Marker_Boundary True digit ((snd (snd q)+crossings) mod 924),p) \<and>
      comma_marker_live_rep
      (Comma_Marker_Boundary False digit ((snd (snd q)+crossings) mod 924),p'))"
proof -
  let ?source = "comma_marker_from_boundary q"
  let ?phase = "(snd (snd q)+crossings) mod 924"
  let ?north = "Comma_Marker_Boundary True digit ?phase"
  let ?zero = "Comma_Marker_Boundary False digit ?phase"
  have source: "?source \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid])
  obtain parent where walk: "comma_marker_walk crossings ?source parent"
    and edges: "comma_marker_edge parent ?north" "comma_marker_edge parent ?zero"
    by (rule comma_source_trace_shared_fork_parent[OF trace
      comma_marker_from_boundary_source(1) comma_marker_from_boundary_source(2)]) blast
  have parent: "parent \<in> comma_marker_carrier"
    by (rule comma_marker_walk_closed[OF walk source])
  have children: "?north \<in> comma_marker_carrier" "?zero \<in> comma_marker_carrier"
    using parent edges by (auto intro: comma_marker_edge_closed)
  have unique: "\<not> (comma_marker_live_rep (?north,p) \<and> comma_marker_live_rep (?zero,p'))" for p p'
  proof
    assume both: "comma_marker_live_rep (?north,p) \<and> comma_marker_live_rep (?zero,p')"
    have "?north = ?zero"
      by (rule comma_marker_live_successor_unique[OF parent edges]) (use both in auto)
    then show False by simp
  qed
  have ordered: "comma_semantic_total_children q =
      [(Comma_N,digit,?phase),(Comma_Z,digit,?phase)]"
    unfolding comma_semantic_total_children_def fork by simp
  show thesis by (rule that[OF ordered walk parent edges children]) (use unique in blast)
qed

theorem comma_physical_fork_nonterminating_choice:
  fixes q :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
    and fork: "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
    and live: "\<not> comma_all_branches_terminate comma_semantic_total_children q"
  shows "\<exists>!child. child \<in> set (comma_semantic_total_children q) \<and>
    \<not> comma_all_branches_terminate comma_semantic_total_children child"
proof -
  let ?phase = "(snd (snd q)+crossings) mod 924"
  let ?north = "(Comma_N,digit,?phase)"
  let ?zero = "(Comma_Z,digit,?phase)"
  let ?p = "924+?phase"
  have trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    by (rule comma_boundary_fork_source_point_trace[OF checked valid fork])
  have ordered: "comma_semantic_total_children q = [?north,?zero]"
    and distinct_live: "\<forall>p p'. \<not> (comma_marker_live_rep
      (Comma_Marker_Boundary True digit ?phase,p) \<and>
      comma_marker_live_rep (Comma_Marker_Boundary False digit ?phase,p'))"
    using comma_physical_fork_at_most_one_live[OF valid trace fork] by (blast)+
  have defined: "comma_semantic_macro_defined q"
    using comma_semantic_total_boundary_checked[OF checked valid]
    unfolding comma_semantic_macro_defined_def by blast
  have admissible: "comma_boundary_valid ?north" "comma_boundary_valid ?zero"
    using comma_semantic_total_children_valid[OF defined valid] ordered by auto
  have exponent: "5 \<le> ?p" and phase: "?p mod 924 = ?phase" by simp_all
  have north: "\<not> comma_all_branches_terminate comma_semantic_total_children ?north \<longleftrightarrow>
      comma_marker_live_rep (Comma_Marker_Boundary True digit ?phase,?p)"
    using comma_physical_survival_iff_marker_live[OF checked admissible(1) exponent phase] by simp
  have zero: "\<not> comma_all_branches_terminate comma_semantic_total_children ?zero \<longleftrightarrow>
      comma_marker_live_rep (Comma_Marker_Boundary False digit ?phase,?p)"
    using comma_physical_survival_iff_marker_live[OF checked admissible(2) exponent phase] by simp
  have exclusive: "\<not> (\<not> comma_all_branches_terminate comma_semantic_total_children ?north \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children ?zero)"
    using distinct_live[rule_format, of ?p ?p] north zero by blast
  show ?thesis
  proof (rule ex_ex1I)
    show "\<exists>child. child \<in> set (comma_semantic_total_children q) \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children child"
      by (rule comma_nonterminating_child[OF live])
  next
    fix x y
    assume x: "x \<in> set (comma_semantic_total_children q) \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children x"
    assume y: "y \<in> set (comma_semantic_total_children q) \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children y"
    show "x = y" using x y exclusive by (auto simp: ordered)
  qed
qed

ML \<open>
  val checked = @{thms comma_physical_fork_at_most_one_live
    comma_physical_fork_nonterminating_choice};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Physical ordered fork live choice" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical ordered fork live choice";
\<close>
end
