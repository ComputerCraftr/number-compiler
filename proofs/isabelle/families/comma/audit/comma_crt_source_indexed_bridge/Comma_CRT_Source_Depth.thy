theory Comma_CRT_Source_Depth
  imports Comma_CRT_Source_Indexed_Bridge Comma_Source_Depth.Comma_Source_Depth
begin

lemma comma_crt_source_level_correspondence:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "q \<in> comma_losing_levels comma_semantic_total_children (set comma_boundary_states) n \<longleftrightarrow>
    comma_crt_source_class summary q \<in> comma_losing_levels
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) n"
  using valid
proof (induction n arbitrary: q)
  case 0
  have v: "comma_boundary_valid q" by fact
  note ordered = comma_crt_source_ordered_action(2)[OF checked v]
  note registered = comma_crt_source_class_registered[OF v, of summary]
  show ?case using v ordered registered
    by (auto simp: comma_boundary_states_set)
next
  case (Suc n)
  let ?physical = comma_semantic_total_children
  let ?quotient = "comma_future_ordered_children (comma_crt_source_action_children summary)"
  let ?class = "comma_crt_source_class summary"
  let ?physical_levels = "comma_losing_levels ?physical (set comma_boundary_states) n"
  let ?quotient_levels = "comma_losing_levels ?quotient (comma_crt_source_classes summary) n"
  have ordered: "map ?class (?physical q) = ?quotient (?class q)"
    by (rule comma_crt_source_ordered_action(2)[OF checked Suc.prems])
  have related: "child \<in> ?physical_levels \<longleftrightarrow> ?class child \<in> ?quotient_levels"
    if child: "child \<in> set (?physical q)" for child
  proof (rule Suc.IH)
    show "comma_boundary_valid child"
      by (rule comma_crt_registered_ordered_child_sources(1)[OF Suc.prems checked child])
  qed
  have subsets: "set (?physical q) \<subseteq> ?physical_levels \<longleftrightarrow>
      set (?quotient (?class q)) \<subseteq> ?quotient_levels"
    unfolding ordered[symmetric] set_map
    using related by blast
  have previous: "q \<in> ?physical_levels \<longleftrightarrow> ?class q \<in> ?quotient_levels"
    by (rule Suc.IH[OF Suc.prems])
  have registered: "?class q \<in> comma_crt_source_classes summary"
    by (rule comma_crt_source_class_registered[OF Suc.prems])
  show ?case using ordered subsets previous registered Suc.prems
    by (auto simp: comma_boundary_states_set)
qed

theorem comma_crt_source_depth_correspondence:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q =
    comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) (comma_crt_source_class summary q)"
  using comma_crt_source_level_correspondence[OF checked valid]
  by (simp only: comma_source_depth_def)

theorem comma_crt_physical_source_depth:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q \<noteq> None \<longleftrightarrow>
    comma_all_branches_terminate comma_semantic_total_children q"
proof (rule comma_source_depth_termination)
  show "q \<in> set comma_boundary_states" using valid by (simp add: comma_boundary_states_set)
  fix x y assume "x \<in> set comma_boundary_states" "y \<in> set (comma_semantic_total_children x)"
  then show "y \<in> set comma_boundary_states"
    using comma_crt_registered_ordered_child_sources(1)[OF _ checked]
    by (auto simp: comma_boundary_states_set)
qed

corollary comma_crt_quotient_depth_termination:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_source_depth
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) (comma_crt_source_class summary q) \<noteq> None \<longleftrightarrow>
    comma_all_branches_terminate comma_semantic_total_children q"
  using comma_crt_source_depth_correspondence[OF checked valid]
    comma_crt_physical_source_depth[OF checked valid] by simp

corollary comma_crt_source_depth_dead_closed:
  assumes dead: "comma_source_depth
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) C \<noteq> None"
    and child: "D \<in> set (comma_future_ordered_children
      (comma_crt_source_action_children summary) C)"
  shows "comma_source_depth
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary) D \<noteq> None"
  by (rule comma_source_depth_dead_child[OF dead child])

theorem comma_crt_source_depth_action:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  defines "D \<equiv> comma_source_depth
    (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_classes summary)"
  shows "(case comma_semantic_total_macro q of
    Comma_Landmine_At delta \<Rightarrow> D (comma_crt_source_class summary q) = Some 0
  | Comma_Fork_At digit delta \<Rightarrow>
      D (comma_crt_source_class summary q) =
        (case (D (comma_crt_source_class summary (Comma_N,digit,(snd (snd q)+delta) mod 924)),
               D (comma_crt_source_class summary (Comma_Z,digit,(snd (snd q)+delta) mod 924))) of
          (Some a,Some b) \<Rightarrow> Some (Suc (max a b)) | _ \<Rightarrow> None))"
proof -
  have admitted: "comma_crt_source_class summary q \<in> comma_crt_source_classes summary"
    by (rule comma_crt_source_class_registered[OF valid])
  note ordered = comma_crt_source_ordered_action(2)[OF checked valid]
  let ?action = "comma_future_ordered_children (comma_crt_source_action_children summary)"
  let ?class = "comma_crt_source_class summary"
  show ?thesis
  proof (cases "comma_semantic_total_macro q")
    case (Comma_Landmine_At delta)
    have empty: "?action (?class q) = []"
      using ordered[symmetric] by (simp add: comma_semantic_total_children_def Comma_Landmine_At)
    show ?thesis using comma_source_depth_terminal[where children="?action", OF admitted empty]
      by (simp add: D_def Comma_Landmine_At)
  next
    case (Comma_Fork_At digit delta)
    let ?phase = "(snd (snd q) + delta) mod 924"
    have pair: "?action (?class q) = [?class (Comma_N,digit,?phase), ?class (Comma_Z,digit,?phase)]"
      using ordered[symmetric] by (simp add: comma_semantic_total_children_def Comma_Fork_At)
    show ?thesis using comma_source_depth_fork[where children="?action", OF admitted pair]
      by (simp add: D_def Comma_Fork_At)
  qed
qed

text \<open>This depth is source-derived. Equality to an independently supplied
historical rank or live bit still requires the corresponding row binding.\<close>

text \<open>Coarse fibers preserve the legacy observation, the exact
source-derived depth, and both ordered child slots. They are defined from
the already registered source classes; no historical selector is assumed.\<close>

definition comma_source_fiber_step where
  "comma_source_fiber_step summary R = {(C,D).
    C \<in> comma_crt_source_classes summary \<and> D \<in> comma_crt_source_classes summary \<and>
    comma_crt_label_control (fst (comma_crt_source_class_payload summary C)) =
      comma_crt_label_control (fst (comma_crt_source_class_payload summary D)) \<and>
    comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) C =
      comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) D \<and>
    list_all2 (\<lambda>x y. (x,y) \<in> R)
      (comma_future_ordered_children (comma_crt_source_action_children summary) C)
      (comma_future_ordered_children (comma_crt_source_action_children summary) D)}"

definition comma_source_fibers where
  "comma_source_fibers summary = gfp (comma_source_fiber_step summary)"

lemma comma_source_fiber_step_mono:
  "mono (comma_source_fiber_step summary)"
proof (rule monoI)
  fix A B :: "comma_boundary_state set rel" assume sub: "A \<subseteq> B"
  show "comma_source_fiber_step summary A \<subseteq> comma_source_fiber_step summary B"
  proof
    fix pair assume member: "pair \<in> comma_source_fiber_step summary A"
    obtain C D where pair: "pair = (C,D)" by (cases pair) auto
    have ordered: "list_all2 (\<lambda>x y. (x,y) \<in> A)
        (comma_future_ordered_children (comma_crt_source_action_children summary) C)
        (comma_future_ordered_children (comma_crt_source_action_children summary) D)"
      using member unfolding pair comma_source_fiber_step_def by blast
    have lifted: "list_all2 (\<lambda>x y. (x,y) \<in> B)
        (comma_future_ordered_children (comma_crt_source_action_children summary) C)
        (comma_future_ordered_children (comma_crt_source_action_children summary) D)"
      by (rule list_all2_mono[OF ordered]) (use sub in blast)
    show "pair \<in> comma_source_fiber_step summary B"
      using member lifted unfolding pair comma_source_fiber_step_def by blast
  qed
qed

lemma comma_source_fibers_unfold:
  "comma_source_fibers summary = comma_source_fiber_step summary (comma_source_fibers summary)"
  unfolding comma_source_fibers_def by (rule gfp_unfold[OF comma_source_fiber_step_mono])

lemma comma_source_fibers_largest:
  assumes "R \<subseteq> comma_source_fiber_step summary R"
  shows "R \<subseteq> comma_source_fibers summary"
  unfolding comma_source_fibers_def by (rule gfp_upperbound, rule assms)

lemma comma_source_quotient_children_closed:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and member: "C \<in> comma_crt_source_classes summary"
  shows "set (comma_future_ordered_children (comma_crt_source_action_children summary) C)
    \<subseteq> comma_crt_source_classes summary"
proof -
  obtain q where valid: "comma_boundary_valid q" and C: "C = comma_crt_source_class summary q"
    using member unfolding comma_crt_source_classes_def quotient_def
      comma_crt_source_class_def comma_boundary_states_set by blast
  show ?thesis using comma_crt_source_registered_children[OF checked valid]
    comma_crt_source_ordered_action(2)[OF checked valid] unfolding C by simp
qed

lemma comma_source_fibers_reflexive:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and member: "C \<in> comma_crt_source_classes summary"
  shows "(C,C) \<in> comma_source_fibers summary"
proof -
  let ?diag = "{(x,x) | x. x \<in> comma_crt_source_classes summary}"
  have post: "?diag \<subseteq> comma_source_fiber_step summary ?diag"
  proof
    fix pair assume "pair \<in> ?diag"
    then obtain D where pair: "pair = (D,D)" and D: "D \<in> comma_crt_source_classes summary" by blast
    have children: "set (comma_future_ordered_children (comma_crt_source_action_children summary) D)
        \<subseteq> comma_crt_source_classes summary"
      by (rule comma_source_quotient_children_closed[OF checked D])
    have ordered: "list_all2 (\<lambda>x y. (x,y) \<in> ?diag)
        (comma_future_ordered_children (comma_crt_source_action_children summary) D)
        (comma_future_ordered_children (comma_crt_source_action_children summary) D)"
      using children by (auto simp: list_all2_same)
    show "pair \<in> comma_source_fiber_step summary ?diag"
      using D ordered unfolding pair comma_source_fiber_step_def by blast
  qed
  have "?diag \<subseteq> comma_source_fibers summary" by (rule comma_source_fibers_largest[OF post])
  then show ?thesis using member by blast
qed

theorem comma_source_fibers_observations:
  assumes pair: "(C,D) \<in> comma_source_fibers summary"
  shows "C \<in> comma_crt_source_classes summary" "D \<in> comma_crt_source_classes summary"
    "comma_crt_label_control (fst (comma_crt_source_class_payload summary C)) =
      comma_crt_label_control (fst (comma_crt_source_class_payload summary D))"
    "comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) C =
      comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) D"
    "list_all2 (\<lambda>x y. (x,y) \<in> comma_source_fibers summary)
      (comma_future_ordered_children (comma_crt_source_action_children summary) C)
      (comma_future_ordered_children (comma_crt_source_action_children summary) D)"
proof -
  have inside: "(C,D) \<in> comma_source_fiber_step summary (comma_source_fibers summary)"
    using pair by (simp only: comma_source_fibers_unfold[symmetric])
  show "C \<in> comma_crt_source_classes summary" "D \<in> comma_crt_source_classes summary"
    "comma_crt_label_control (fst (comma_crt_source_class_payload summary C)) =
      comma_crt_label_control (fst (comma_crt_source_class_payload summary D))"
    "comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) C =
      comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) D"
    "list_all2 (\<lambda>x y. (x,y) \<in> comma_source_fibers summary)
      (comma_future_ordered_children (comma_crt_source_action_children summary) C)
      (comma_future_ordered_children (comma_crt_source_action_children summary) D)"
    using inside unfolding comma_source_fiber_step_def by auto
qed

lemma comma_source_fibers_symmetric:
  assumes pair: "(C,D) \<in> comma_source_fibers summary"
  shows "(D,C) \<in> comma_source_fibers summary"
proof -
  let ?B = "comma_source_fibers summary"
  let ?R = "?B\<inverse>"
  have post: "?R \<subseteq> comma_source_fiber_step summary ?R"
  proof
    fix p assume "p \<in> ?R"
    then obtain x y where p: "p = (x,y)" and related: "(y,x) \<in> ?B"
      by (cases p) auto
    note facts = comma_source_fibers_observations[OF related]
    have ordered: "list_all2 (\<lambda>x y. (x,y) \<in> ?R)
        (comma_future_ordered_children (comma_crt_source_action_children summary) x)
        (comma_future_ordered_children (comma_crt_source_action_children summary) y)"
      using facts(5) by (auto simp: list_all2_conv_all_nth)
    show "p \<in> comma_source_fiber_step summary ?R"
      using facts(1-4) ordered unfolding p comma_source_fiber_step_def by auto
  qed
  have "?R \<subseteq> ?B" by (rule comma_source_fibers_largest[OF post])
  then show ?thesis using pair by auto
qed

lemma comma_source_fibers_transitive:
  assumes left: "(C,D) \<in> comma_source_fibers summary"
    and right: "(D,E) \<in> comma_source_fibers summary"
  shows "(C,E) \<in> comma_source_fibers summary"
proof -
  let ?B = "comma_source_fibers summary"
  let ?R = "?B O ?B"
  let ?children = "comma_future_ordered_children (comma_crt_source_action_children summary)"
  have post: "?R \<subseteq> comma_source_fiber_step summary ?R"
  proof
    fix p assume "p \<in> ?R"
    then obtain x y z where p: "p = (x,z)" and xy: "(x,y) \<in> ?B" and yz: "(y,z) \<in> ?B"
      by (cases p) auto
    note a = comma_source_fibers_observations[OF xy]
    note b = comma_source_fibers_observations[OF yz]
    have lengths: "length (?children x) = length (?children y)"
      "length (?children y) = length (?children z)"
      using a(5) b(5) by (auto simp: list_all2_conv_all_nth)
    have point: "(?children x ! i, ?children z ! i) \<in> ?R"
      if i: "i < length (?children x)" for i
    proof -
      have "(?children x ! i, ?children y ! i) \<in> ?B"
        using a(5) i by (auto simp: list_all2_conv_all_nth)
      moreover have "(?children y ! i, ?children z ! i) \<in> ?B"
        using b(5) i lengths by (auto simp: list_all2_conv_all_nth)
      ultimately show ?thesis by auto
    qed
    have ordered: "list_all2 (\<lambda>x z. (x,z) \<in> ?R) (?children x) (?children z)"
      using lengths point by (auto simp: list_all2_conv_all_nth)
    show "p \<in> comma_source_fiber_step summary ?R"
      using a(1-4) b(1-4) ordered unfolding p comma_source_fiber_step_def by auto
  qed
  have "?R \<subseteq> ?B" by (rule comma_source_fibers_largest[OF post])
  then show ?thesis using left right by auto
qed

lemma comma_source_fibers_equiv:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
  shows "equiv (comma_crt_source_classes summary) (comma_source_fibers summary)"
  unfolding equiv_def refl_on_def sym_def trans_def
  by (auto intro: comma_source_fibers_reflexive[OF checked] comma_source_fibers_symmetric
      dest: comma_source_fibers_observations(1,2) elim: comma_source_fibers_transitive)

lemma comma_source_fibers_liveness:
  assumes pair: "(C,D) \<in> comma_source_fibers summary"
  shows "comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) C = None \<longleftrightarrow>
      comma_source_depth (comma_future_ordered_children (comma_crt_source_action_children summary))
        (comma_crt_source_classes summary) D = None"
  using comma_source_fibers_observations(4)[OF pair] by simp

theorem comma_source_fibers_physical_observations:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q" "comma_boundary_valid r"
    and related: "(comma_crt_source_class summary q, comma_crt_source_class summary r)
      \<in> comma_source_fibers summary"
  shows "comma_crt_coarse_control (comma_semantic_total_macro q) =
      comma_crt_coarse_control (comma_semantic_total_macro r)"
    "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q =
      comma_source_depth comma_semantic_total_children (set comma_boundary_states) r"
    "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
      comma_all_branches_terminate comma_semantic_total_children r"
    "list_all2 (\<lambda>x y. (x,y) \<in> comma_source_fibers summary)
      (map (comma_crt_source_class summary) (comma_semantic_total_children q))
      (map (comma_crt_source_class summary) (comma_semantic_total_children r))"
proof -
  have control: "comma_crt_label_control
      (fst (comma_crt_source_class_payload summary (comma_crt_source_class summary x))) =
      Some (comma_crt_coarse_control (comma_semantic_total_macro x))"
    if admitted: "comma_boundary_valid x" for x
    using comma_crt_source_coarse_ordered_action(1)[OF checked admitted]
      comma_crt_source_class_registered[OF admitted, of summary]
    by (simp add: comma_crt_source_control_lookup_def comma_crt_source_action_lookup_def
        split: prod.splits)
  show "comma_crt_coarse_control (comma_semantic_total_macro q) =
      comma_crt_coarse_control (comma_semantic_total_macro r)"
    using comma_source_fibers_observations(3)[OF related] control[OF valid(1)] control[OF valid(2)]
    by simp
  show depths: "comma_source_depth comma_semantic_total_children (set comma_boundary_states) q =
      comma_source_depth comma_semantic_total_children (set comma_boundary_states) r"
    using comma_source_fibers_observations(4)[OF related]
      comma_crt_source_depth_correspondence[OF checked valid(1)]
      comma_crt_source_depth_correspondence[OF checked valid(2)] by simp
  show "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
      comma_all_branches_terminate comma_semantic_total_children r"
    using depths comma_crt_physical_source_depth[OF checked valid(1)]
      comma_crt_physical_source_depth[OF checked valid(2)] by simp
  show "list_all2 (\<lambda>x y. (x,y) \<in> comma_source_fibers summary)
      (map (comma_crt_source_class summary) (comma_semantic_total_children q))
      (map (comma_crt_source_class summary) (comma_semantic_total_children r))"
    using comma_source_fibers_observations(5)[OF related]
      comma_crt_source_ordered_action(2)[OF checked valid(1)]
      comma_crt_source_ordered_action(2)[OF checked valid(2)] by simp
qed

text \<open>These fibers define ordered physical observations, not historical numeric
selector identifiers. A source-to-historical morphism remains a separate obligation.\<close>

lemma comma_source_fibers_same_class:
  assumes related: "(C,D) \<in> comma_source_fibers summary"
  shows "comma_source_fibers summary `` {C} = comma_source_fibers summary `` {D}"
  using related comma_source_fibers_symmetric comma_source_fibers_transitive by blast

theorem comma_source_fibers_physical_ordered_classes:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q" "comma_boundary_valid r"
    and related: "(comma_crt_source_class summary q, comma_crt_source_class summary r)
      \<in> comma_source_fibers summary"
  shows "map (\<lambda>x. comma_source_fibers summary `` {comma_crt_source_class summary x})
      (comma_semantic_total_children q) =
    map (\<lambda>x. comma_source_fibers summary `` {comma_crt_source_class summary x})
      (comma_semantic_total_children r)"
proof -
  have ordered: "list_all2 (\<lambda>x y. (x,y) \<in> comma_source_fibers summary)
      (map (comma_crt_source_class summary) (comma_semantic_total_children q))
      (map (comma_crt_source_class summary) (comma_semantic_total_children r))"
    by (rule comma_source_fibers_physical_observations(4)[OF checked valid related])
  have "map (\<lambda>C. comma_source_fibers summary `` {C})
      (map (comma_crt_source_class summary) (comma_semantic_total_children q)) =
    map (\<lambda>C. comma_source_fibers summary `` {C})
      (map (comma_crt_source_class summary) (comma_semantic_total_children r))"
    using ordered by (induction rule: list_all2_induct) (auto dest: comma_source_fibers_same_class)
  then show ?thesis by (simp only: map_map comp_def)
qed

ML \<open>
  val facts = @{thms comma_source_level_mono comma_source_depth_some
    comma_source_depth_none comma_source_level_children comma_source_depth_dead_child
    comma_source_level_fork comma_source_depth_live_fork
    comma_source_depth_terminal comma_source_depth_fork_some comma_source_depth_fork_none
    comma_source_depth_fork comma_source_level_uniform_list comma_source_termination_has_level
    comma_source_depth_termination comma_crt_source_level_correspondence
    comma_crt_source_depth_correspondence comma_crt_physical_source_depth
    comma_crt_quotient_depth_termination comma_crt_source_depth_dead_closed
    comma_crt_source_depth_action
    comma_source_fiber_step_mono comma_source_fibers_unfold comma_source_fibers_largest
    comma_source_quotient_children_closed comma_source_fibers_reflexive
    comma_source_fibers_observations comma_source_fibers_symmetric
    comma_source_fibers_transitive comma_source_fibers_equiv comma_source_fibers_liveness
    comma_source_fibers_physical_observations comma_source_fibers_same_class
    comma_source_fibers_physical_ordered_classes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "source-derived ordered termination depth" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted source depth";
\<close>

end
