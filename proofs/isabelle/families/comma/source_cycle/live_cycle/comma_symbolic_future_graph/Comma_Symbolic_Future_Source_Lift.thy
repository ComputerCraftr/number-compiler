theory Comma_Symbolic_Future_Source_Lift
  imports Comma_Symbolic_Future_Graph
begin

text \<open>The quotient class graph can select an actual source edge only after
each ordered physical slot has been proved equal to its class slot.  A
source and its physical children remain separate from the class address;
source-specific weights and cuts are not identified by this graph.\<close>

locale comma_symbolic_future_source =
  comma_symbolic_future_graph states live class_children
  for states :: "'a set" and live :: "'a set"
    and class_children :: "'a \<Rightarrow> 'a option \<times> 'a option" +
  fixes admitted :: "'b \<Rightarrow> bool"
    and class_of :: "'b \<Rightarrow> 'a"
    and source_children :: "'b \<Rightarrow> 'b option \<times> 'b option"
  assumes source_class_admitted: "admitted q \<Longrightarrow> class_of q \<in> states"
    and source_child_admitted: "admitted q \<Longrightarrow>
      comma_future_edge source_children q slot = Some r \<Longrightarrow> admitted r"
    and source_slots_exact: "admitted q \<Longrightarrow> slot<2 \<Longrightarrow>
      map_option class_of (comma_future_edge source_children q slot) =
        comma_future_edge class_children (class_of q) slot"
begin

definition comma_future_source_child :: "'b \<Rightarrow> 'b" where
  "comma_future_source_child q = the
    (comma_future_edge source_children q (comma_future_live_slot (class_of q)))"

lemma selected_physical_child:
  assumes admitted: "admitted q" and live: "class_of q \<in> live"
  shows "comma_future_edge source_children q (comma_future_live_slot (class_of q)) =
      Some (comma_future_source_child q)"
    "admitted (comma_future_source_child q)"
    "class_of (comma_future_source_child q) = comma_future_live_child (class_of q)"
    "class_of (comma_future_source_child q) \<in> live"
proof -
  have slot: "comma_future_live_slot (class_of q) < 2"
    by (rule live_slot_exact(1)[OF live])
  have class_edge: "comma_future_edge class_children (class_of q)
      (comma_future_live_slot (class_of q)) = Some (comma_future_live_child (class_of q))"
    by (rule live_slot_exact(3)[OF live])
  have mapped: "map_option class_of
      (comma_future_edge source_children q (comma_future_live_slot (class_of q))) =
      Some (comma_future_live_child (class_of q))"
    using source_slots_exact[OF admitted slot] class_edge by simp
  then obtain r where physical: "comma_future_edge source_children q
      (comma_future_live_slot (class_of q)) = Some r"
    and class_eq: "class_of r = comma_future_live_child (class_of q)"
    by (cases "comma_future_edge source_children q (comma_future_live_slot (class_of q))") auto
  have selected: "comma_future_source_child q = r"
    unfolding comma_future_source_child_def using physical by simp
  show edge: "comma_future_edge source_children q (comma_future_live_slot (class_of q)) =
      Some (comma_future_source_child q)"
    using selected physical by simp
  show "admitted (comma_future_source_child q)"
    by (rule source_child_admitted[OF admitted edge])
  show "class_of (comma_future_source_child q) = comma_future_live_child (class_of q)"
    using selected class_eq by simp
  then show "class_of (comma_future_source_child q) \<in> live"
    using live_slot_exact(2)[OF live] by simp
qed

lemma selected_physical_orbit:
  assumes admitted: "admitted q" and live: "class_of q \<in> live"
  shows "admitted ((comma_future_source_child ^^ n) q) \<and>
    class_of ((comma_future_source_child ^^ n) q) \<in> live"
proof (induction n)
  case 0 then show ?case using admitted live by simp
next
  case (Suc n)
  have "admitted (comma_future_source_child ((comma_future_source_child ^^ n) q))"
    and "class_of (comma_future_source_child ((comma_future_source_child ^^ n) q)) \<in> live"
    using selected_physical_child(2,4) Suc.IH by blast+
  then show ?case by (simp add: funpow_Suc_right)
qed

lemma live_source_infinite_path:
  assumes "admitted q" "class_of q \<in> live"
  shows "\<exists>path :: nat \<Rightarrow> 'b. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n)))"
proof -
  let ?path = "\<lambda>n. (comma_future_source_child ^^ n) q"
  have edge: "\<And>n. \<exists>slot<2. comma_future_edge source_children (?path n) slot = Some (?path (Suc n))"
    using selected_physical_orbit[OF assms] selected_physical_child(1) live_slot_exact(1)
    by (auto simp: funpow_Suc_right)
  have edges: "\<forall>n. \<exists>slot<2. comma_future_edge source_children (?path n) slot = Some (?path (Suc n))"
    using edge by blast
  show ?thesis by (rule exI[of _ ?path], rule conjI) (simp, rule edges)
qed

lemma source_path_projects:
  assumes initial: "admitted (path 0)"
    and edge: "\<And>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))"
  shows "\<forall>n. \<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot =
    Some (class_of (path (Suc n)))"
proof -
  have all_admitted: "admitted (path n)" for n
  proof (induction n)
    case 0 then show ?case using initial by simp
  next
    case (Suc n)
    obtain slot where "comma_future_edge source_children (path n) slot = Some (path (Suc n))"
      using edge[of n] by blast
    then show ?case using source_child_admitted[OF Suc.IH] by blast
  qed
  show ?thesis
  proof (intro allI)
    fix n
    obtain slot where slot: "slot<2" "comma_future_edge source_children (path n) slot = Some (path (Suc n))"
      using edge[of n] by blast
    have "comma_future_edge class_children (class_of (path n)) slot = Some (class_of (path (Suc n)))"
      using source_slots_exact[OF all_admitted[of n] slot(1)] slot(2) by simp
    then show "\<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot = Some (class_of (path (Suc n)))"
      using slot(1) by blast
  qed
qed


lemma source_path_admitted:
  assumes initial: "admitted (path 0)"
    and edges: "\<And>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))"
  shows "admitted (path n)"
proof (induction n)
  case 0 then show ?case using initial by simp
next
  case (Suc n)
  obtain slot where "comma_future_edge source_children (path n) slot = Some (path (Suc n))"
    using edges[of n] by blast
  then show ?case using source_child_admitted[OF Suc.IH] by blast
qed

lemma infinite_source_path_follows_selected_slot:
  assumes initial: "admitted (path 0)" and live: "class_of (path 0) \<in> live"
    and edges: "\<And>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))"
  shows "path (Suc n) = comma_future_source_child (path n)"
proof -
  have all_classes: "\<forall>n. \<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot =
      Some (class_of (path (Suc n)))"
    by (rule source_path_projects[OF initial edges])
  have graph_edge: "\<And>n. \<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot =
      Some (class_of (path (Suc n)))" using all_classes by blast
  have chosen: "class_of (path n) \<in> live \<and>
      class_of (path (Suc n)) = comma_future_live_child (class_of (path n))"
    by (rule infinite_path_follows_live_slot[OF refl live graph_edge])
  have admitted: "admitted (path n)" by (rule source_path_admitted[OF initial edges])
  obtain slot where slot: "slot<2" "comma_future_edge source_children (path n) slot = Some (path (Suc n))"
    using edges[of n] by blast
  have class_edge: "comma_future_edge class_children (class_of (path n)) slot = Some (class_of (path (Suc n)))"
    using source_slots_exact[OF admitted slot(1)] slot(2) by simp
  have current_live: "class_of (path n) \<in> live" using chosen by simp
  have target_eq: "class_of (path (Suc n)) = comma_future_live_child (class_of (path n))"
    using chosen by simp
  have target_live: "class_of (path (Suc n)) \<in> live"
    using live_slot_exact(2)[OF current_live] target_eq by simp
  have exact_slot: "slot = comma_future_live_slot (class_of (path n))"
    by (rule live_slot_exact(4)[OF current_live slot(1) class_edge target_live])
  have exact_child: "comma_future_edge source_children (path n) (comma_future_live_slot (class_of (path n))) =
      Some (comma_future_source_child (path n))"
    by (rule selected_physical_child(1)[OF admitted current_live])
  show ?thesis using slot(2) exact_slot exact_child by simp
qed

corollary infinite_source_paths_agree:
  assumes admitted: "admitted q" and live: "class_of q \<in> live"
    and left0: "left 0 = q" and right0: "right 0 = q"
    and left_edges: "\<And>n. \<exists>slot<2. comma_future_edge source_children (left n) slot = Some (left (Suc n))"
    and right_edges: "\<And>n. \<exists>slot<2. comma_future_edge source_children (right n) slot = Some (right (Suc n))"
  shows "left n = right n"
proof (induction n)
  case 0 then show ?case using left0 right0 by simp
next
  case (Suc n)
  have left_initial: "admitted (left 0)" "class_of (left 0) \<in> live"
    using admitted live left0 by simp_all
  have right_initial: "admitted (right 0)" "class_of (right 0) \<in> live"
    using admitted live right0 by simp_all
  have "left (Suc n) = comma_future_source_child (left n)"
    by (rule infinite_source_path_follows_selected_slot[OF left_initial left_edges])
  moreover have "right (Suc n) = comma_future_source_child (right n)"
    by (rule infinite_source_path_follows_selected_slot[OF right_initial right_edges])
  ultimately show ?case using Suc.IH by simp
qed

lemma dead_source_no_infinite_path:
  assumes admitted: "admitted q" and dead: "class_of q \<notin> live"
  shows "\<not> (\<exists>path :: nat \<Rightarrow> 'b. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))))"
proof
  assume "\<exists>path :: nat \<Rightarrow> 'b. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n)))"
  then obtain path :: "nat \<Rightarrow> 'b" where head: "path 0 = q"
    and edges: "\<And>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))" by blast
  have initial: "admitted (path 0)" using admitted head by simp
  have projected: "\<forall>n. \<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot =
      Some (class_of (path (Suc n)))"
    by (rule source_path_projects[OF initial edges])
  have graph_path: "\<exists>p :: nat \<Rightarrow> 'a. p 0 = class_of q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge class_children (p n) slot = Some (p (Suc n)))"
  proof (rule exI[of _ "\<lambda>n. class_of (path n)"], rule conjI)
    show "class_of (path 0) = class_of q" using head by simp
    show "\<forall>n. \<exists>slot<2. comma_future_edge class_children (class_of (path n)) slot =
      Some (class_of (path (Suc n)))" by (rule projected)
  qed
  show False using dead_no_infinite_path[OF source_class_admitted[OF admitted] dead] graph_path by blast
qed

theorem source_live_iff_infinite_path:
  assumes "admitted q"
  shows "class_of q \<in> live \<longleftrightarrow> (\<exists>path :: nat \<Rightarrow> 'b. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge source_children (path n) slot = Some (path (Suc n))))"
  using assms live_source_infinite_path dead_source_no_infinite_path by blast

end

ML \<open>
  val checked = @{thms comma_symbolic_future_source.selected_physical_child
    comma_symbolic_future_source.live_source_infinite_path
    comma_symbolic_future_source.source_path_projects
    comma_symbolic_future_source.infinite_source_path_follows_selected_slot
    comma_symbolic_future_source.infinite_source_paths_agree
    comma_symbolic_future_source.dead_source_no_infinite_path
    comma_symbolic_future_source.source_live_iff_infinite_path};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in future source lift";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped future source lift" else ();
\<close>
end
