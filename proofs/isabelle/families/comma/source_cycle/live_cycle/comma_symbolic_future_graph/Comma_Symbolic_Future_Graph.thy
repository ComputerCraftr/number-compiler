theory Comma_Symbolic_Future_Graph
  imports Main
begin

text \<open>An authenticated graph supplies both ordered child slots, including
empty slots at terminal outcomes.  The finite dead subgraph has no cycle and
each live row has exactly one live slot.  These properties are independent of
any numeric rank or chosen enumeration of the source classes.  A concrete
instance must still authenticate its rows against the source crossing.\<close>

definition comma_future_edge :: "('a \<Rightarrow> 'a option \<times> 'a option) \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> 'a option" where
  "comma_future_edge children q slot =
    (if slot = 0 then fst (children q)
     else if slot = 1 then snd (children q) else None)"

definition comma_future_dead_edges ::
  "'a set \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> 'a option \<times> 'a option) \<Rightarrow> ('a \<times> 'a) set" where
  "comma_future_dead_edges states live children =
    {(r,q). q \<in> states \<and> q \<notin> live \<and> r \<in> states \<and>
      (\<exists>slot<2. comma_future_edge children q slot = Some r)}"

lemma comma_duplicate_live_edges_fail_unique_slot:
  assumes left: "comma_future_edge children q 0 = Some r"
    and right: "comma_future_edge children q 1 = Some r"
    and live: "r \<in> winners"
  shows "\<not> (\<exists>!slot. slot<2 \<and>
    (\<exists>target\<in>winners. comma_future_edge children q slot = Some target))"
proof
  assume unique: "\<exists>!slot. slot<2 \<and>
    (\<exists>target\<in>winners. comma_future_edge children q slot = Some target)"
  have zero: "0 < (2::nat) \<and>
    (\<exists>target\<in>winners. comma_future_edge children q 0 = Some target)"
    using left live by auto
  have one: "1 < (2::nat) \<and>
    (\<exists>target\<in>winners. comma_future_edge children q 1 = Some target)"
    using right live by auto
  obtain selected where selected: "\<And>slot. slot<2 \<and>
    (\<exists>target\<in>winners. comma_future_edge children q slot = Some target) \<Longrightarrow>
    slot = selected"
    using unique by (elim ex1E) blast
  have "(0::nat) = selected" by (rule selected[OF zero])
  moreover have "(1::nat) = selected" by (rule selected[OF one])
  ultimately show False by simp
qed

locale comma_symbolic_future_graph =
  fixes states :: "'a set" and live :: "'a set"
    and children :: "'a \<Rightarrow> 'a option \<times> 'a option"
  assumes states_finite: "finite states"
    and live_admitted: "live \<subseteq> states"
    and edge_closed: "q \<in> states \<Longrightarrow> comma_future_edge children q slot = Some r \<Longrightarrow> r \<in> states"
    and dead_closed: "q \<in> states \<Longrightarrow> q \<notin> live \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r \<notin> live"
    and live_slot: "q \<in> live \<Longrightarrow>
      \<exists>!slot. slot<2 \<and> (\<exists>r\<in>live. comma_future_edge children q slot = Some r)"
    and dead_acyclic: "acyclic (comma_future_dead_edges states live children)"
begin

lemma dead_edges_finite:
  "finite (comma_future_dead_edges states live children)"
  unfolding comma_future_dead_edges_def
  by (rule finite_subset[of _ "states \<times> states"]) (auto simp: states_finite)

lemma dead_edges_wf: "wf (comma_future_dead_edges states live children)"
  by (rule finite_acyclic_wf[OF dead_edges_finite dead_acyclic])

definition comma_future_live_slot :: "'a \<Rightarrow> nat" where
  "comma_future_live_slot q =
    (THE slot. slot<2 \<and> (\<exists>r\<in>live. comma_future_edge children q slot = Some r))"

definition comma_future_live_child :: "'a \<Rightarrow> 'a" where
  "comma_future_live_child q = the (comma_future_edge children q (comma_future_live_slot q))"

lemma live_slot_exact:
  assumes "q \<in> live"
  shows "comma_future_live_slot q < 2"
    "comma_future_live_child q \<in> live"
    "comma_future_edge children q (comma_future_live_slot q) = Some (comma_future_live_child q)"
    "slot < 2 \<Longrightarrow> comma_future_edge children q slot = Some r \<Longrightarrow> r \<in> live \<Longrightarrow> slot = comma_future_live_slot q"
proof -
  have selected: "comma_future_live_slot q < 2 \<and>
      (\<exists>r\<in>live. comma_future_edge children q (comma_future_live_slot q) = Some r)"
    unfolding comma_future_live_slot_def by (rule theI'[OF live_slot[OF assms]])
  then obtain chosen where chosen: "chosen \<in> live"
    "comma_future_edge children q (comma_future_live_slot q) = Some chosen" by blast
  show "comma_future_live_slot q < 2" using selected by blast
  show "comma_future_live_child q \<in> live"
    unfolding comma_future_live_child_def using chosen by simp
  show "comma_future_edge children q (comma_future_live_slot q) = Some (comma_future_live_child q)"
    unfolding comma_future_live_child_def using chosen by simp
  assume "slot < 2" "comma_future_edge children q slot = Some r" "r \<in> live"
  then have valid_slot: "slot < 2 \<and> (\<exists>r\<in>live. comma_future_edge children q slot = Some r)" by blast
  have "comma_future_live_slot q = slot"
    unfolding comma_future_live_slot_def by (rule the1_equality[OF live_slot[OF assms] valid_slot])
  then show "slot = comma_future_live_slot q" by simp
qed

lemma live_orbit:
  assumes "q \<in> live"
  shows "(comma_future_live_child ^^ n) q \<in> live"
  using assms by (induction n) (simp_all add: funpow_Suc_right live_slot_exact)

lemma live_infinite_path:
  assumes "q \<in> live"
  shows "\<exists>path :: nat \<Rightarrow> 'a. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n)))"
proof -
  let ?path = "\<lambda>n. (comma_future_live_child ^^ n) q"
  have edge: "\<And>n. \<exists>slot<2. comma_future_edge children (?path n) slot = Some (?path (Suc n))"
    using live_slot_exact(1,3)[OF live_orbit[OF assms]] by (auto simp: funpow_Suc_right)
  have edges: "\<forall>n. \<exists>slot<2. comma_future_edge children (?path n) slot = Some (?path (Suc n))"
    using edge by blast
  show ?thesis by (rule exI[of _ ?path], rule conjI) (simp, rule edges)
qed

lemma dead_no_infinite_path:
  assumes admitted: "q \<in> states" and dead: "q \<notin> live"
  shows "\<not> (\<exists>path :: nat \<Rightarrow> 'a. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n))))"
  using admitted dead
proof (induction q rule: wf_induct_rule[OF dead_edges_wf, case_names less])
  case (less q)
  show ?case
  proof
    assume "\<exists>path :: nat \<Rightarrow> 'a. path 0 = q \<and>
      (\<forall>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n)))"
    then obtain path :: "nat \<Rightarrow> 'a" where start: "path 0 = q"
      and edges: "\<And>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n))" by blast
    obtain slot where slot: "slot<2" "comma_future_edge children q slot = Some (path 1)"
      using edges[of 0] start by auto
    have child: "path 1 \<in> states" "path 1 \<notin> live"
      using edge_closed[OF less.prems(1) slot(2)] dead_closed[OF less.prems slot(2)] by auto
    have decrease: "(path 1,q) \<in> comma_future_dead_edges states live children"
      using less.prems child slot unfolding comma_future_dead_edges_def by blast
    have tail: "\<exists>tail :: nat \<Rightarrow> 'a. tail 0 = path 1 \<and>
      (\<forall>n. \<exists>slot<2. comma_future_edge children (tail n) slot = Some (tail (Suc n)))"
      by (rule exI[of _ "\<lambda>n. path (Suc n)"]) (simp add: edges)
    show False using less.IH[OF decrease child] tail by blast
  qed
qed

theorem live_iff_infinite_path:
  assumes "q \<in> states"
  shows "q \<in> live \<longleftrightarrow> (\<exists>path :: nat \<Rightarrow> 'a. path 0 = q \<and>
    (\<forall>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n))))"
  using assms live_infinite_path dead_no_infinite_path by blast

text \<open>At a live source the ordered slot is forced for every infinite
path.  Slot identity remains significant even when two slots name the same
class, so a duplicate live target cannot satisfy the unique-slot premise.\<close>

lemma infinite_path_follows_live_slot:
  assumes first: "path 0 = q" and initial: "q \<in> live"
    and edges: "\<And>n. \<exists>slot<2. comma_future_edge children (path n) slot = Some (path (Suc n))"
  shows "path n \<in> live \<and> path (Suc n) = comma_future_live_child (path n)"
proof -
  have each_live: "path n \<in> live" for n
  proof (induction n)
    case 0
    then show ?case using first initial by simp
  next
    case (Suc n)
    obtain slot where slot: "slot<2" "comma_future_edge children (path n) slot = Some (path (Suc n))"
      using edges[of n] by blast
    have admitted: "path n \<in> states" using Suc.IH live_admitted by blast
    have child: "path (Suc n) \<in> states" by (rule edge_closed[OF admitted slot(2)])
    have tail: "\<exists>tail :: nat \<Rightarrow> 'a. tail 0 = path (Suc n) \<and>
      (\<forall>k. \<exists>slot<2. comma_future_edge children (tail k) slot = Some (tail (Suc k)))"
      by (rule exI[of _ "\<lambda>k. path (Suc n + k)"]) (simp add: edges)
    show ?case using dead_no_infinite_path[OF child] tail by blast
  qed
  obtain slot where slot: "slot<2" "comma_future_edge children (path n) slot = Some (path (Suc n))"
    using edges[of n] by blast
  have chosen: "slot = comma_future_live_slot (path n)"
    by (rule live_slot_exact(4)[OF each_live slot each_live])
  have exact: "comma_future_edge children (path n) (comma_future_live_slot (path n)) =
      Some (comma_future_live_child (path n))"
    by (rule live_slot_exact(3)[OF each_live])
  show ?thesis using each_live slot chosen exact by simp
qed

lemma infinite_paths_agree:
  assumes initial: "q \<in> live" and left0: "left 0 = q" and right0: "right 0 = q"
    and left_edges: "\<And>n. \<exists>slot<2. comma_future_edge children (left n) slot = Some (left (Suc n))"
    and right_edges: "\<And>n. \<exists>slot<2. comma_future_edge children (right n) slot = Some (right (Suc n))"
  shows "left n = right n"
proof (induction n)
  case 0 then show ?case using left0 right0 by simp
next
  case (Suc n)
  have l: "left (Suc n) = comma_future_live_child (left n)"
    using infinite_path_follows_live_slot[OF left0 initial left_edges, of n] by blast
  have r: "right (Suc n) = comma_future_live_child (right n)"
    using infinite_path_follows_live_slot[OF right0 initial right_edges, of n] by blast
  show ?case using l r Suc.IH by simp
qed

end

ML \<open>
  val checked = @{thms comma_duplicate_live_edges_fail_unique_slot
    comma_symbolic_future_graph.live_slot_exact
    comma_symbolic_future_graph.live_infinite_path
    comma_symbolic_future_graph.dead_no_infinite_path
    comma_symbolic_future_graph.live_iff_infinite_path
    comma_symbolic_future_graph.infinite_path_follows_live_slot
    comma_symbolic_future_graph.infinite_paths_agree};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in symbolic future graph";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped symbolic future graph" else ();
\<close>
end
