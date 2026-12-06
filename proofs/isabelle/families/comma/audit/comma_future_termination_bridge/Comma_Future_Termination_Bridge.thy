theory Comma_Future_Termination_Bridge
  imports Comma_Future_Class_Transport.Comma_Future_Class_Transport
begin

text \<open>Compositional child-termination theorems can certify a dead graph
without an ordered deletion list. The graph edges and the ordered physical
source binding remain independent, explicit premises.\<close>

lemma comma_terminating_member_has_edge_minimum:
  assumes terminates: "comma_all_branches_terminate children q"
    and edge_children: "\<And>r q. (r,q) \<in> edges \<Longrightarrow> r \<in> set (children q)"
    and member: "q \<in> Q"
  shows "\<exists>z\<in>Q. \<forall>r. (r,z) \<in> edges \<longrightarrow> r \<notin> Q"
  using terminates member
proof (induction rule: comma_all_branches_terminate.induct)
  case (terminal q)
  have no_edge: "\<And>r. (r,q) \<in> edges \<Longrightarrow> False"
  proof -
    fix r assume edge: "(r,q) \<in> edges"
    have "r \<in> set (children q)" by (rule edge_children[OF edge])
    then show False using terminal.hyps by simp
  qed
  show ?case using terminal.prems no_edge by blast
next
  case (branch q)
  show ?case
  proof (cases "\<exists>r\<in>Q. (r,q) \<in> edges")
    case False
    then show ?thesis using branch.prems by blast
  next
    case True
    then obtain r where in_Q: "r\<in>Q" and edge: "(r,q)\<in>edges" by blast
    have child: "r\<in>set (children q)" by (rule edge_children[OF edge])
    show ?thesis by (rule branch.IH[OF child in_Q])
  qed
qed

theorem comma_future_dead_acyclic_from_termination:
  assumes terminated: "\<And>q. q\<in>states \<Longrightarrow> q\<notin>live \<Longrightarrow>
      comma_all_branches_terminate (comma_future_ordered_children children) q"
  shows "acyclic (comma_future_dead_edges states live children)"
proof (rule wf_acyclic, unfold wf_eq_minimal, intro allI impI)
  fix Q :: "'a set" and x :: 'a
  assume x: "x\<in>Q"
  let ?dead = "states - live"
  let ?edges = "comma_future_dead_edges states live children"
  show "\<exists>z\<in>Q. \<forall>r. (r,z)\<in>?edges \<longrightarrow> r\<notin>Q"
  proof (cases "Q \<inter> ?dead = {}")
    case True
    then have "x\<notin>?dead" using x by blast
    then show ?thesis using x
      by (auto simp: comma_future_dead_edges_def)
  next
    case False
    then obtain q where q: "q\<in>Q" "q\<in>states" "q\<notin>live" by blast
    have edge_children: "\<And>r q. (r,q)\<in>?edges \<Longrightarrow>
        r\<in>set (comma_future_ordered_children children q)"
    proof -
      fix r q assume edge: "(r,q)\<in>?edges"
      have witness: "\<exists>slot<2. comma_future_edge children q slot = Some r"
        using edge by (auto simp only: comma_future_dead_edges_def mem_Collect_eq prod.case)
      show "r\<in>set (comma_future_ordered_children children q)"
        by (rule comma_future_ordered_children_member[THEN iffD2, OF witness])
    qed
    show ?thesis by (rule comma_terminating_member_has_edge_minimum
      [OF terminated[OF q(2,3)] edge_children q(1)])
  qed
qed


lemma comma_terminating_graph_rejects_self_edge:
  assumes "q\<in>set (children q)"
  shows "\<not> comma_all_branches_terminate children q"
proof
  assume terminated: "comma_all_branches_terminate children q"
  have loop: "\<exists>path :: nat \<Rightarrow> 'a. path 0=q \<and>
      (\<forall>n. path (Suc n) \<in> set (children (path n)))"
    by (rule exI[of _ "\<lambda>_. q"]) (use assms in simp)
  show False using comma_termination_excludes_infinite_path[OF terminated] loop by blast
qed

theorem comma_terminating_graph_physical_future:
  assumes finite: "finite states" and live_admitted: "live \<subseteq> states"
    and closed: "\<And>q slot r. q\<in>states \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r\<in>states"
    and dead_closed: "\<And>q slot r. q\<in>states \<Longrightarrow> q\<notin>live \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r\<notin>live"
    and one_live: "\<And>q. q\<in>live \<Longrightarrow>
      \<exists>!slot. slot<2 \<and> (\<exists>r\<in>live. comma_future_edge children q slot = Some r)"
    and terminated: "\<And>q. q\<in>states \<Longrightarrow> q\<notin>live \<Longrightarrow>
      comma_all_branches_terminate (comma_future_ordered_children children) q"
    and source: "\<And>q. comma_boundary_valid q \<Longrightarrow> class_of q\<in>states"
    and defined: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and ordered: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      map class_of (comma_semantic_total_children q) =
        comma_future_ordered_children children (class_of q)"
  shows "comma_boundary_future_certificate (\<lambda>q. class_of q\<in>live)"
proof -
  interpret graph: comma_symbolic_future_graph states live children
  proof unfold_locales
    show "finite states" by (rule finite)
    show "live \<subseteq> states" by (rule live_admitted)
    show "\<And>q slot r. q\<in>states \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r\<in>states"
      by (rule closed)
    show "\<And>q slot r. q\<in>states \<Longrightarrow> q\<notin>live \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r\<notin>live"
      by (rule dead_closed)
    show "\<And>q. q\<in>live \<Longrightarrow>
      \<exists>!slot. slot<2 \<and> (\<exists>r\<in>live. comma_future_edge children q slot = Some r)"
      by (rule one_live)
    show "acyclic (comma_future_dead_edges states live children)"
      by (rule comma_future_dead_acyclic_from_termination[OF terminated])
  qed
  show ?thesis by (rule graph.checked_physical_future[OF source defined ordered])
qed

ML \<open>
  val checked = @{thms comma_terminating_member_has_edge_minimum
    comma_future_dead_acyclic_from_termination comma_terminating_graph_rejects_self_edge
    comma_terminating_graph_physical_future};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "compositional finite future" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Compositional future depends on an oracle or skip";
\<close>
end
