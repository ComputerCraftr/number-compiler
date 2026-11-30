theory Comma_Marker_Rejected_Exit
  imports Comma_Marker_Incoming.Comma_Marker_Incoming
    Comma_Normalized_Marker_Liveness.Comma_Normalized_Marker_Liveness
    Comma_Symbolic_Marker_Trace_Walk.Comma_Symbolic_Marker_Trace_Walk
    Comma_Finite_Injective_Rejection.Comma_Finite_Injective_Rejection
begin

abbreviation comma_marker_admitted_edge where
  "comma_marker_admitted_edge u v \<equiv> u \<in> comma_marker_carrier \<and> comma_marker_edge u v"

lemma comma_marker_project_live_edge:
  assumes "comma_marker_live_rep left" "comma_marker_rep_edge left right"
  shows "comma_marker_admitted_edge (fst left) (fst right)"
proof -
  obtain marker p following q elapsed terminal outcome where
    left: "left = (marker,p)" and right: "right = (following,q)"
    and receipt: "comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,terminal,outcome)"
    and outgoing: "following \<in> set (comma_marker_outgoing (comma_marker_phase marker) outcome)"
    using assms(2) by (auto simp: comma_marker_rep_edge_def)
  have admitted: "marker \<in> comma_marker_carrier"
    and phase: "p mod 924 = comma_marker_phase marker"
    using assms(1) by (simp_all add: comma_marker_live_rep_def left)
  have decisive: "comma_decisive_endpoint_round (comma_marker_phase marker) (comma_marker_source marker) = outcome"
    using comma_symbolic_round_receipt_control[of p "comma_marker_source marker"] receipt phase by simp
  show ?thesis using admitted outgoing by (simp add: comma_marker_edge_def left right decisive)
qed

lemma comma_marker_walk_prepend_infinite_path:
  assumes "comma_marker_walk n first target"
    and "\<exists>path. path 0 = target \<and> (\<forall>i. comma_marker_admitted_edge (path i) (path (Suc i)))"
    and "first \<in> comma_marker_carrier"
  shows "\<exists>path. path 0 = first \<and> (\<forall>i. comma_marker_admitted_edge (path i) (path (Suc i)))"
  using assms
proof (induction rule: comma_marker_walk.induct)
  case zero
  then show ?case by simp
next
  case (step first middle n target)
  have admitted: "middle \<in> comma_marker_carrier"
    by (rule comma_marker_edge_closed[OF step.prems(2) step.hyps(1)])
  obtain path where head: "path 0 = middle"
    and edges: "\<And>i. comma_marker_admitted_edge (path i) (path (Suc i))"
    using step.IH[OF step.prems(1) admitted] by blast
  let ?path = "\<lambda>i. case i of 0 \<Rightarrow> first | Suc j \<Rightarrow> path j"
  have all: "comma_marker_admitted_edge (?path i) (?path (Suc i))" for i
    using head edges step.hyps(1) step.prems(2) by (cases i) auto
  show ?case
  proof (rule exI[where x="?path"], rule conjI)
    show "?path 0 = first" by simp
    show "\<forall>i. comma_marker_admitted_edge (?path i) (?path (Suc i))"
      by (rule allI) (rule all)
  qed
qed

theorem comma_marker_exit_reachable_rejected:
  assumes source: "source \<in> comma_marker_carrier" "source \<in> live_cycle"
    and predecessor: "\<And>x. x \<in> live_cycle \<Longrightarrow> \<exists>y\<in>live_cycle. comma_marker_admitted_edge y x"
    and escape: "comma_marker_edge source rejected" "rejected \<notin> live_cycle"
    and walk: "comma_marker_walk n rejected target"
  shows "\<not> comma_marker_live_rep (target,p)"
proof
  assume "comma_marker_live_rep (target,p)"
  then obtain physical where start: "physical 0 = (target,p)"
    and transport: "\<And>i. comma_marker_live_rep (physical i) \<and>
      comma_marker_rep_edge (physical i) (physical (Suc i))"
    using comma_marker_live_rep_infinite_path by blast
  let ?projected = "\<lambda>i. fst (physical i)"
  have projected: "comma_marker_admitted_edge (?projected i) (?projected (Suc i))" for i
    by (rule comma_marker_project_live_edge[OF conjunct1[OF transport[of i]] conjunct2[OF transport[of i]]])
  have tail: "\<exists>path. path 0 = target \<and> (\<forall>i. comma_marker_admitted_edge (path i) (path (Suc i)))"
  proof (rule exI[where x="?projected"], rule conjI)
    show "?projected 0 = target" using start by simp
    show "\<forall>i. comma_marker_admitted_edge (?projected i) (?projected (Suc i))"
      by (rule allI) (rule projected)
  qed
  have at_exit: "rejected \<in> comma_marker_carrier"
    by (rule comma_marker_edge_closed[OF source(1) escape(1)])
  obtain tail_path where tail_start: "tail_path 0 = rejected"
    and tail_edges: "\<And>i. comma_marker_admitted_edge (tail_path i) (tail_path (Suc i))"
    using comma_marker_walk_prepend_infinite_path[OF walk tail at_exit] by blast
  let ?path = "\<lambda>i. case i of 0 \<Rightarrow> source | Suc j \<Rightarrow> tail_path j"
  have edges: "comma_marker_admitted_edge (?path i) (?path (Suc i))" for i
    using tail_start tail_edges source(1) escape(1) by (cases i) auto
  have closed: "v \<in> comma_marker_carrier" if "u \<in> comma_marker_carrier"
    "comma_marker_admitted_edge u v" for u v
    using that by (blast intro: comma_marker_edge_closed)
  have incoming: "a = b" if "comma_marker_admitted_edge a v" "comma_marker_admitted_edge b v" for a b v
    using that by (auto simp: comma_marker_edge_def intro: comma_actual_marker_incoming_injective)
  have start: "?path 0 \<in> comma_marker_carrier" "?path 0 \<in> live_cycle"
    "?path 1 \<notin> live_cycle" using source escape tail_start by simp_all
  show False by (rule comma_finite_injective_rejected_edge[OF comma_marker_carrier_finite
    closed incoming predecessor start edges])
qed

ML \<open>
  val checked = @{thms comma_marker_project_live_edge comma_marker_walk_prepend_infinite_path
    comma_marker_exit_reachable_rejected};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Rejected physical marker exit" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Rejected physical marker exit"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
