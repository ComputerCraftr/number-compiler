theory Comma_Symbolic_Future_Physical
  imports Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Source_Lift
    Comma_Literal_Unique.Comma_Literal_Unique
begin

ML_file "../../../shared/arithmetic/comma_entry_arithmetic/Proof_Dependency_Audit.ML"

lemma comma_unique_literal_path_unbounded:
  fixes n source terminal_value :: nat
  assumes "comma_unique_literal_path n source terminal_value"
  shows "comma_literal_unbounded source \<longleftrightarrow> comma_literal_unbounded terminal_value"
proof
  assume "comma_literal_unbounded source"
  with assms show "comma_literal_unbounded terminal_value"
  proof (induction rule: comma_unique_literal_path.induct)
    case (zero source)
    then show ?case .
  next
    case (step source successor n terminal_value)
    obtain v where "comma_child source v" "comma_literal_unbounded v"
      using comma_literal_unbounded_has_child[OF step.prems] by blast
    then have "comma_literal_unbounded successor" using step.hyps(1)[of v] by simp
    then show ?case by (rule step.IH)
  qed
next
  assume "comma_literal_unbounded terminal_value"
  then show "comma_literal_unbounded source"
    by (rule comma_literal_unbounded_prefix[OF comma_unique_literal_path_literal[OF assms]])
qed

context comma_symbolic_future_source
begin

text \<open>The source graph can decide physical liveness once its slot
receipt accounts for every child of the first decisive scalar. Dead classes
use only the checked acyclic relation. Live classes accumulate one or more
literal edges per selected slot, so physical lengths are unbounded.\<close>

theorem physical_live_iff_literal_unbounded:
  fixes physical :: "'b \<Rightarrow> nat"
  assumes receipt: "\<And>q. admitted q \<Longrightarrow>
    \<exists>duration terminal. comma_unique_literal_path duration (physical q) terminal \<and>
      (\<forall>value. comma_child terminal value \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> value = physical r))"
    and source: "admitted source"
  shows "class_of source \<in> live \<longleftrightarrow> comma_literal_unbounded (physical source)"
proof -
  have losing: "\<not> comma_literal_unbounded (physical q)"
    if "admitted q" "class_of q = cid" "cid \<notin> live" for q cid
    using that
  proof (induction cid arbitrary: q rule: wf_induct_rule[OF dead_edges_wf, case_names checked_class])
    case (checked_class cid)
    note valid = checked_class.prems(1)
    obtain duration terminal where path: "comma_unique_literal_path duration (physical q) terminal"
      and edges: "\<And>value. comma_child terminal value \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> value = physical r)"
      using receipt[OF valid] by blast
    show ?case
    proof
      assume "comma_literal_unbounded (physical q)"
      hence "comma_literal_unbounded terminal" using comma_unique_literal_path_unbounded[OF path] by simp
      then obtain child_value where child_value: "comma_child terminal child_value" "comma_literal_unbounded child_value"
        using comma_literal_unbounded_has_child by blast
      obtain slot r where slot: "slot < 2" and r: "comma_future_edge source_children q slot = Some r"
        and target: "child_value = physical r" using child_value(1) edges[of child_value] by blast
      have class_edge: "comma_future_edge class_children cid slot = Some (class_of r)"
        using source_slots_exact[OF valid slot] r checked_class.prems(2) by simp
      have valid_child: "admitted r" by (rule source_child_admitted[OF valid r])
      have cid: "cid \<in> states" using source_class_admitted[OF valid] checked_class.prems(2) by simp
      have child: "class_of r \<in> states" by (rule edge_closed[OF cid class_edge])
      have dead_child: "class_of r \<notin> live" by (rule dead_closed[OF cid checked_class.prems(3) class_edge])
      have edge: "(class_of r,cid) \<in> comma_future_dead_edges states live class_children"
        using cid checked_class.prems(3) child slot class_edge by (auto simp: comma_future_dead_edges_def)
      have "\<not> comma_literal_unbounded (physical r)"
        by (rule checked_class.IH[OF edge valid_child refl dead_child])
      with child_value(2) target show False by simp
    qed
  qed

  have alive: "\<exists>duration\<ge>bound. \<exists>terminal_value. comma_literal_path duration (physical q) terminal_value"
    if "admitted q" "class_of q \<in> live" for q bound
    using that
  proof (induction bound arbitrary: q)
    case 0
    show ?case by (auto intro: comma_literal_path.zero)
  next
    case (Suc bound)
    note admitted = Suc.prems(1)
    note live = Suc.prems(2)
    let ?successor = "comma_future_source_child q"
    let ?slot = "comma_future_live_slot (class_of q)"
    note selected = selected_physical_child[OF admitted live]
    obtain first terminal where path: "comma_unique_literal_path first (physical q) terminal"
      and edges: "\<And>value. comma_child terminal value \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> value = physical r)"
      using receipt[OF admitted] by blast
    have slot: "?slot < 2" by (rule live_slot_exact(1)[OF live])
    have child: "comma_child terminal (physical ?successor)"
      using edges[of "physical ?successor"] slot selected(1) by blast
    have head: "comma_literal_path (Suc first) (physical q) (physical ?successor)"
      by (rule comma_literal_path_snoc[OF comma_unique_literal_path_literal[OF path] child])
    obtain later terminal_value where later: "bound \<le> later" and tail: "comma_literal_path later (physical ?successor) terminal_value"
      using Suc.IH[OF selected(2,4)] by blast
    have "Suc bound \<le> Suc first + later" using later by arith
    then show ?case using comma_literal_path_append[OF head tail] by blast
  qed
  show ?thesis
  proof
    assume live: "class_of source \<in> live"
    show "comma_literal_unbounded (physical source)"
      unfolding comma_literal_unbounded_def
      by (intro allI; rule alive[OF source live])
  next
    assume unbounded: "comma_literal_unbounded (physical source)"
    show "class_of source \<in> live"
    proof (rule ccontr)
      assume dead: "class_of source \<notin> live"
      have "\<not> comma_literal_unbounded (physical source)"
        by (rule losing[OF source refl dead])
      with unbounded show False by contradiction
    qed
  qed
qed

end

ML \<open>
  val checked = @{thms comma_unique_literal_path_unbounded
    comma_symbolic_future_source.physical_live_iff_literal_unbounded};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Physical Future graph liveness" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Physical Future liveness"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
