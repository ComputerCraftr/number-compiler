theory Comma_Source_Depth
  imports Comma_Future_Graph.Comma_Future_Safety
begin

text \<open>Depth is the least existing losing level of the actual ordered
source action. It is not a historical class identifier or an imported rank.\<close>

definition comma_source_depth :: "('a \<Rightarrow> 'a list) \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> nat option" where
  "comma_source_depth children states q =
    (if \<exists>n. q \<in> comma_losing_levels children states n
     then Some (LEAST n. q \<in> comma_losing_levels children states n) else None)"

lemma comma_source_level_mono:
  assumes "m \<le> n" "q \<in> comma_losing_levels children states m"
  shows "q \<in> comma_losing_levels children states n"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  consider "m \<le> n" | "m = Suc n" using Suc.prems(1) by arith
  then show ?case
  proof cases
    case 1
    have "q \<in> comma_losing_levels children states n"
      by (rule Suc.IH[OF 1 Suc.prems(2)])
    then show ?thesis by (rule subsetD[OF comma_losing_levels_mono[of children states n]])
  next
    case 2
    then show ?thesis using Suc.prems(2) by simp
  qed
qed

lemma comma_source_depth_some:
  "comma_source_depth children states q = Some n \<longleftrightarrow>
    q \<in> comma_losing_levels children states n \<and>
    (\<forall>k<n. q \<notin> comma_losing_levels children states k)"
proof
  assume result: "comma_source_depth children states q = Some n"
  then have exists: "\<exists>k. q \<in> comma_losing_levels children states k"
    and least: "(LEAST k. q \<in> comma_losing_levels children states k) = n"
    by (auto simp: comma_source_depth_def split: if_splits)
  have member: "q \<in> comma_losing_levels children states n"
    using LeastI_ex[OF exists] least by simp
  have minimal: "\<forall>k<n. q \<notin> comma_losing_levels children states k"
    using not_less_Least[where P="\<lambda>k. q \<in> comma_losing_levels children states k"] least
    by blast
  show "q \<in> comma_losing_levels children states n \<and>
      (\<forall>k<n. q \<notin> comma_losing_levels children states k)"
    using member minimal by blast
next
  assume result: "q \<in> comma_losing_levels children states n \<and>
      (\<forall>k<n. q \<notin> comma_losing_levels children states k)"
  have least: "(LEAST k. q \<in> comma_losing_levels children states k) = n"
  proof (rule Least_equality)
    show "q \<in> comma_losing_levels children states n" using result by blast
    fix k assume "q \<in> comma_losing_levels children states k"
    then show "n \<le> k" using result by (metis not_less)
  qed
  show "comma_source_depth children states q = Some n"
    using result least by (auto simp: comma_source_depth_def)
qed

lemma comma_source_depth_none:
  "comma_source_depth children states q = None \<longleftrightarrow>
    (\<forall>n. q \<notin> comma_losing_levels children states n)"
  by (auto simp: comma_source_depth_def split: if_splits)

lemma comma_source_level_children:
  assumes member: "q \<in> comma_losing_levels children states n"
    and nonempty: "children q \<noteq> []"
  shows "set (children q) \<subseteq> comma_losing_levels children states n"
  using member
proof (induction n)
  case 0
  then show ?case using nonempty by simp
next
  case (Suc n)
  then show ?case using comma_losing_levels_mono[of children states n] by auto
qed

text \<open>Dead means all branches terminate. Its closure quantifies over every
ordered child, not merely one selected child.\<close>

lemma comma_source_depth_dead_child:
  assumes dead: "comma_source_depth children states q \<noteq> None"
    and child: "r \<in> set (children q)"
  shows "comma_source_depth children states r \<noteq> None"
proof -
  obtain n where depth: "comma_source_depth children states q = Some n"
    using dead by (cases "comma_source_depth children states q") auto
  have member: "q \<in> comma_losing_levels children states n"
    by (rule conjunct1[OF comma_source_depth_some[THEN iffD1, OF depth]])
  have nonempty: "children q \<noteq> []" using child by auto
  have "r \<in> comma_losing_levels children states n"
    by (rule subsetD[OF comma_source_level_children[OF member nonempty] child])
  then show ?thesis by (auto simp: comma_source_depth_none)
qed

lemma comma_source_level_fork:
  assumes admitted: "q \<in> states" and fork: "children q = [north,zero]"
  shows "q \<in> comma_losing_levels children states (Suc n) \<longleftrightarrow>
    north \<in> comma_losing_levels children states n \<and>
    zero \<in> comma_losing_levels children states n"
proof
  assume member: "q \<in> comma_losing_levels children states (Suc n)"
  show "north \<in> comma_losing_levels children states n \<and>
      zero \<in> comma_losing_levels children states n"
  proof (cases "q \<in> comma_losing_levels children states n")
    case True
    then show ?thesis using comma_source_level_children[OF True] fork by auto
  next
    case False
    then show ?thesis using member fork by auto
  qed
next
  assume "north \<in> comma_losing_levels children states n \<and>
    zero \<in> comma_losing_levels children states n"
  then show "q \<in> comma_losing_levels children states (Suc n)"
    using admitted fork by auto
qed

lemma comma_source_depth_terminal:
  assumes "q \<in> states" "children q = []"
  shows "comma_source_depth children states q = Some 0"
  using assms by (auto simp: comma_source_depth_some)

lemma comma_source_depth_fork_some:
  assumes admitted: "q \<in> states" and fork: "children q = [north,zero]"
    and left: "comma_source_depth children states north = Some a"
    and right: "comma_source_depth children states zero = Some b"
  shows "comma_source_depth children states q = Some (Suc (max a b))"
proof (subst comma_source_depth_some, intro conjI)
  have left_member: "north \<in> comma_losing_levels children states a"
    and right_member: "zero \<in> comma_losing_levels children states b"
    using left right by (auto simp: comma_source_depth_some)
  have left_max: "north \<in> comma_losing_levels children states (max a b)"
    by (rule comma_source_level_mono[OF _ left_member]) simp
  have right_max: "zero \<in> comma_losing_levels children states (max a b)"
    by (rule comma_source_level_mono[OF _ right_member]) simp
  show "q \<in> comma_losing_levels children states (Suc (max a b))"
    using comma_source_level_fork[where children=children, OF admitted fork] left_max right_max by blast
  show "\<forall>k<Suc (max a b). q \<notin> comma_losing_levels children states k"
  proof (intro allI impI notI)
    fix k assume bound: "k < Suc (max a b)"
      and member: "q \<in> comma_losing_levels children states k"
    show False
    proof (cases k)
      case 0
      with member fork show False by simp
    next
      case (Suc n)
      have children: "north \<in> comma_losing_levels children states n"
        "zero \<in> comma_losing_levels children states n"
        using comma_source_level_fork[where children=children, OF admitted fork, of n] member Suc by blast+
      have left_min: "\<And>j. j < a \<Longrightarrow> north \<notin> comma_losing_levels children states j"
        using left by (auto simp: comma_source_depth_some)
      have right_min: "\<And>j. j < b \<Longrightarrow> zero \<notin> comma_losing_levels children states j"
        using right by (auto simp: comma_source_depth_some)
      have "n < a \<or> n < b" using bound Suc by linarith
      then show False using left_min right_min children by blast
    qed
  qed
qed

lemma comma_source_depth_fork_none:
  assumes admitted: "q \<in> states" and fork: "children q = [north,zero]"
    and absent: "comma_source_depth children states north = None \<or>
      comma_source_depth children states zero = None"
  shows "comma_source_depth children states q = None"
proof (subst comma_source_depth_none, intro allI notI)
  fix n assume member: "q \<in> comma_losing_levels children states n"
  show False
  proof (cases n)
    case 0
    with member fork show False by simp
  next
    case (Suc k)
    then have children: "north \<in> comma_losing_levels children states k"
      "zero \<in> comma_losing_levels children states k"
      using member comma_source_level_fork[where children=children, OF admitted fork, of k] by blast+
    show False using absent children by (auto simp: comma_source_depth_none)
  qed
qed

theorem comma_source_depth_fork:
  assumes "q \<in> states" "children q = [north,zero]"
  shows "comma_source_depth children states q =
    (case (comma_source_depth children states north, comma_source_depth children states zero) of
      (Some a, Some b) \<Rightarrow> Some (Suc (max a b)) | _ \<Rightarrow> None)"
  using comma_source_depth_fork_some[where children=children, OF assms] comma_source_depth_fork_none[where children=children, OF assms]
  by (cases "comma_source_depth children states north"; cases "comma_source_depth children states zero") auto

text \<open>At a fork nontermination yields at least one live child. Exactly
one requires the separate exclusion of two live children.\<close>

lemma comma_source_depth_live_fork:
  assumes admitted: "q \<in> states" and fork: "children q = [north,zero]"
  shows "comma_source_depth children states q = None \<longleftrightarrow>
    (comma_source_depth children states north = None \<or>
     comma_source_depth children states zero = None)"
  using comma_source_depth_fork[where children=children, OF admitted fork]
  by (cases "comma_source_depth children states north";
      cases "comma_source_depth children states zero") auto

lemma comma_source_level_uniform_list:
  assumes "\<And>child. child \<in> set xs \<Longrightarrow> \<exists>n. child \<in> comma_losing_levels children states n"
  shows "\<exists>n. set xs \<subseteq> comma_losing_levels children states n"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons child xs)
  obtain a where child: "child \<in> comma_losing_levels children states a"
    using Cons.prems by auto
  obtain b where tail: "set xs \<subseteq> comma_losing_levels children states b"
    using Cons.IH Cons.prems by auto
  have head_max: "child \<in> comma_losing_levels children states (max a b)"
    by (rule comma_source_level_mono[OF _ child]) simp
  have tail_max: "set xs \<subseteq> comma_losing_levels children states (max a b)"
  proof
    fix item assume "item \<in> set xs"
    then have item: "item \<in> comma_losing_levels children states b" using tail by blast
    show "item \<in> comma_losing_levels children states (max a b)"
      by (rule comma_source_level_mono[OF _ item]) simp
  qed
  show ?case using head_max tail_max by auto
qed

lemma comma_source_termination_has_level:
  assumes terminated: "comma_all_branches_terminate children q"
    and admitted: "q \<in> states"
    and closed: "\<And>x y. x \<in> states \<Longrightarrow> y \<in> set (children x) \<Longrightarrow> y \<in> states"
  shows "\<exists>n. q \<in> comma_losing_levels children states n"
  using terminated admitted
proof (induction rule: comma_all_branches_terminate.induct)
  case (terminal q)
  then show ?case by (intro exI[of _ 0]) simp
next
  case (branch q)
  have child_level: "\<exists>n. child \<in> comma_losing_levels children states n"
    if child: "child \<in> set (children q)" for child
    by (rule branch.IH[OF child closed[OF branch.prems child]])
  obtain n where all: "set (children q) \<subseteq> comma_losing_levels children states n"
    using comma_source_level_uniform_list[OF child_level] by blast
  have "q \<in> comma_losing_levels children states (Suc n)"
    using branch.hyps(1) branch.prems all by auto
  then show ?case by blast
qed

lemma comma_source_depth_termination:
  assumes "q \<in> states"
    and "\<And>x y. x \<in> states \<Longrightarrow> y \<in> set (children x) \<Longrightarrow> y \<in> states"
  shows "comma_source_depth children states q \<noteq> None \<longleftrightarrow>
    comma_all_branches_terminate children q"
  using comma_source_termination_has_level[OF _ assms]
    comma_losing_levels_terminate
  by (auto simp: comma_source_depth_none)

ML \<open>
  val facts = @{thms comma_source_level_mono comma_source_depth_some
    comma_source_depth_none comma_source_level_children comma_source_depth_dead_child
    comma_source_level_fork comma_source_depth_live_fork comma_source_depth_terminal
    comma_source_depth_fork_some comma_source_depth_fork_none comma_source_depth_fork
    comma_source_level_uniform_list comma_source_termination_has_level comma_source_depth_termination};
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted generic source depth";
\<close>

end
