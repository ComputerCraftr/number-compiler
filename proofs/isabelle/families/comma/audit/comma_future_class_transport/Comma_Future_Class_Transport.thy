theory Comma_Future_Class_Transport
  imports Comma_Ordered_Future.Comma_Ordered_Future
    Comma_Symbolic_Future_Certificate.Comma_Symbolic_Future_Certificate
    Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
    Comma_CRT_Selector_Coverage.Comma_CRT_Selector_Coverage
begin

lemma comma_crt_physical_clock_shift:
  "comma_crt_shifted_clock (int delta) (comma_summary_clock_of phase) =
    comma_summary_clock_of ((phase+delta) mod 924)"
proof -
  have axis: "comma_crt_shifted_axis (int delta) m (phase mod m) = (phase+delta) mod m" for m
    by (simp only: comma_crt_shifted_axis_def of_nat_add[symmetric]
      zmod_int[symmetric] nat_int mod_add_left_eq)
  show ?thesis
    using comma_summary_clock_924[of "phase+delta"]
    by (simp add: comma_crt_shifted_clock_def comma_crt_axis_def comma_summary_clock_of_def axis)
qed

lemma comma_boundary_children_crt_order:
  assumes "comma_semantic_total_macro q = outcome"
  shows "map (\<lambda>(kind,digit,phase). read kind digit (comma_summary_clock_of phase))
      (comma_semantic_total_children q) =
    (let clock = comma_summary_clock_of (snd (snd q)) in case outcome of
      Comma_Landmine_At delta \<Rightarrow> []
    | Comma_Fork_At digit delta \<Rightarrow>
        [read Comma_N digit (comma_crt_shifted_clock (int delta) clock),
         read Comma_Z digit (comma_crt_shifted_clock (int delta) clock)])"
  by (cases outcome) (simp_all add: comma_semantic_total_children_def assms comma_crt_physical_clock_shift)

definition comma_future_ordered_children where
  "comma_future_ordered_children children q =
    List.map_filter (comma_future_edge children q) [0,1]"

lemma comma_future_ordered_children_member:
  "r \<in> set (comma_future_ordered_children children q) \<longleftrightarrow>
    (\<exists>slot<2. comma_future_edge children q slot = Some r)"
proof -
  let ?edge = "comma_future_edge children q"
  have children_image: "set (comma_future_ordered_children children q) =
      Option.these (?edge ` set [0,1])"
    by (simp only: comma_future_ordered_children_def image_filter_set_eq[symmetric]
      Option.image_filter_eq)
  have members: "r \<in> set (comma_future_ordered_children children q) \<longleftrightarrow>
    ?edge 0 = Some r \<or> ?edge 1 = Some r"
    unfolding children_image Option.these_unfold
    by (simp only: list.set image_insert image_empty mem_Collect_eq insert_iff empty_iff; blast)
  show ?thesis unfolding members
  proof
    assume "?edge 0 = Some r \<or> ?edge 1 = Some r"
    then show "\<exists>slot<2. ?edge slot = Some r"
    proof (elim disjE)
      assume "?edge 0 = Some r"
      then show ?thesis by (intro exI[where x=0]) simp
    next
      assume "?edge 1 = Some r"
      then show ?thesis by (intro exI[where x=1]) simp
    qed
  next
    assume "\<exists>slot<2. ?edge slot = Some r"
    then obtain slot where bound: "slot < 2" and edge: "?edge slot = Some r" by blast
    have "slot = 0 \<or> slot = 1" using bound by arith
    then show "?edge 0 = Some r \<or> ?edge 1 = Some r" using edge by auto
  qed
qed

lemma comma_filter_present_children:
  "filter P (List.map_filter f slots) =
    List.map_filter f (filter (\<lambda>slot. \<exists>r. f slot = Some r \<and> P r) slots)"
  by (induction slots) (auto split: option.splits)

context comma_symbolic_future_graph
begin

lemma ordered_dead_terminates:
  assumes admitted: "q \<in> states" and dead: "q \<notin> live"
  shows "comma_all_branches_terminate (comma_future_ordered_children children) q"
  using admitted dead
proof (induction q rule: wf_induct_rule[OF dead_edges_wf, case_names step])
  case (step q)
  let ?list = "comma_future_ordered_children children"
  show ?case
  proof (cases "?list q = []")
    case True
    then show ?thesis by (rule comma_all_branches_terminate.terminal)
  next
    case False
    show ?thesis
    proof (rule comma_all_branches_terminate.branch)
      show "?list q \<noteq> []" by (rule False)
    next
      fix r assume present: "r \<in> set (?list q)"
      have response: "\<exists>slot<2. comma_future_edge children q slot = Some r"
        by (rule iffD1[OF comma_future_ordered_children_member present])
      then obtain slot where slot: "slot<2" "comma_future_edge children q slot = Some r"
        by (elim exE conjE)
      have child: "r \<in> states" "r \<notin> live"
        by (rule edge_closed[OF step.prems(1) slot(2)], rule dead_closed[OF step.prems slot(2)])
      have edge: "(r,q) \<in> comma_future_dead_edges states live children"
        by (simp add: comma_future_dead_edges_def step.prems child(1) response)
      show "comma_all_branches_terminate ?list r"
        by (rule step.IH[OF edge child])
    qed
  qed
qed

lemma ordered_live_has_one:
  assumes winner: "q \<in> live"
  shows "length (filter (\<lambda>r. r \<in> live) (comma_future_ordered_children children q)) = 1"
proof -
  let ?accept = "\<lambda>slot. \<exists>r. comma_future_edge children q slot = Some r \<and> r \<in> live"
  let ?selected = "comma_future_live_slot q"
  have accepted: "?accept slot \<longleftrightarrow> slot=?selected" if "slot<2" for slot
  proof
    assume "?accept slot"
    then obtain r where "comma_future_edge children q slot = Some r" "r \<in> live"
      by (elim exE conjE)
    then show "slot=?selected" by (rule live_slot_exact(4)[OF winner that])
  next
    assume "slot=?selected"
    then show "?accept slot"
      using live_slot_exact(2,3)[OF winner] by (intro exI[of _ "comma_future_live_child q"]) simp
  qed
  have position: "?selected=0 \<or> ?selected=1"
    using live_slot_exact(1)[OF winner] by arith
  have slots: "filter ?accept [0,1] = [?selected]"
    using accepted[of 0] accepted[of 1] position by auto
  show ?thesis
    unfolding comma_future_ordered_children_def comma_filter_present_children slots
    by (simp add: live_slot_exact(3)[OF winner])
qed

theorem checked_physical_future:
  assumes images: "\<And>q. comma_boundary_valid q \<Longrightarrow> class_of q \<in> states"
    and defined: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and ordered: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      map class_of (comma_semantic_total_children q) = comma_future_ordered_children children (class_of q)"
  shows "comma_boundary_future_certificate (\<lambda>q. class_of q \<in> live)"
proof (rule comma_future_certificate_from_ordered_classes[where
    class_of=class_of and class_children="comma_future_ordered_children children"
    and live="\<lambda>r. r \<in> live", unfolded comp_def])
  show "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    by (rule defined)
  show "\<And>q. comma_boundary_valid q \<Longrightarrow>
    map class_of (comma_semantic_total_children q) = comma_future_ordered_children children (class_of q)"
    by (rule ordered)
  show "\<And>q. comma_boundary_valid q \<Longrightarrow> class_of q \<notin> live
      \<Longrightarrow> comma_all_branches_terminate (comma_future_ordered_children children) (class_of q)"
    by (rule ordered_dead_terminates[OF images])
  show "\<And>q. comma_boundary_valid q \<Longrightarrow> class_of q \<in> live
      \<Longrightarrow> length (filter (\<lambda>r. r \<in> live)
        (comma_future_ordered_children children (class_of q))) = 1"
    by (rule ordered_live_has_one)
qed

end

theorem comma_checked_rows_physical_future:
  assumes graph: "comma_future_class_rows_checked rows dead_order"
    and source: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      class_of q \<in> comma_future_class_states rows"
    and defined: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and ordered: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      map class_of (comma_semantic_total_children q) =
        comma_future_ordered_children (comma_future_class_children rows) (class_of q)"
  shows "comma_boundary_future_certificate (\<lambda>q. class_of q \<in> comma_future_class_live_states rows)"
proof -
  interpret observed: comma_symbolic_future_graph "comma_future_class_states rows"
    "comma_future_class_live_states rows" "comma_future_class_children rows"
  proof unfold_locales
    let ?states = "comma_future_class_states rows"
    let ?live = "comma_future_class_live_states rows"
    let ?children = "comma_future_class_children rows"
    note certificate = comma_future_class_rows_checked_graph_facts[OF graph]
    show "finite ?states" by (rule certificate(1))
    show "?live \<subseteq> ?states" by (rule certificate(2))
    show "\<And>q slot r. q \<in> ?states \<Longrightarrow> comma_future_edge ?children q slot = Some r \<Longrightarrow>
      r \<in> ?states" by (rule certificate(3))
    show "\<And>q slot r. q \<in> ?states \<Longrightarrow> q \<notin> ?live \<Longrightarrow>
      comma_future_edge ?children q slot = Some r \<Longrightarrow> r \<notin> ?live"
      using certificate(4) by blast
    show "\<And>q. q \<in> ?live \<Longrightarrow>
      \<exists>!slot. slot<2 \<and> (\<exists>r\<in>?live. comma_future_edge ?children q slot = Some r)"
      by (rule certificate(5))
    show "acyclic (comma_future_dead_edges ?states ?live ?children)" by (rule certificate(6))
  qed
  show ?thesis by (rule observed.checked_physical_future[OF source defined ordered])
qed

ML \<open>
  val checked = @{thms comma_crt_physical_clock_shift comma_boundary_children_crt_order
    comma_future_ordered_children_member
    comma_symbolic_future_graph.ordered_dead_terminates
    comma_symbolic_future_graph.ordered_live_has_one
    comma_symbolic_future_graph.checked_physical_future comma_checked_rows_physical_future};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "ordered physical future transport" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Ordered physical future transport depends on an oracle or skip";
\<close>

end
