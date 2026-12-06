theory Comma_Future_Descent_Lift
  imports Comma_Future_Structural_Check
    Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
begin

text \<open>
Generic bridges for the weaker structural future certificate.  The certificate
requires closure, strict rank decrease on every child of a ranked state, and a
unique unranked child.  These lemmas intentionally do not recover the legacy
exact-rank predecessor law or make any claim about a concrete cycle or source
root.
\<close>

inductive comma_semantic_surviving_delta_path ::
  "(comma_boundary_state \<Rightarrow> nat option) \<Rightarrow> nat \<Rightarrow>
    comma_boundary_state \<Rightarrow> comma_boundary_state \<Rightarrow> nat \<Rightarrow> bool"
  for rank where
  empty: "comma_semantic_surviving_delta_path rank 0 q q 0"
| step: "comma_semantic_macro_defined q \<Longrightarrow>
    comma_semantic_total_macro q = Comma_Fork_At a d \<Longrightarrow>
    target \<in> set (comma_semantic_total_children q) \<Longrightarrow> rank target = None \<Longrightarrow>
    comma_semantic_surviving_delta_path rank steps target final_state rest \<Longrightarrow>
    comma_semantic_surviving_delta_path rank (Suc steps) q final_state (d+rest)"

lemma comma_semantic_surviving_delta_path_append:
  assumes first: "comma_semantic_surviving_delta_path rank n q middle a"
    and second: "comma_semantic_surviving_delta_path rank m middle final_state b"
  shows "comma_semantic_surviving_delta_path rank (n+m) q final_state (a+b)"
  using first second
  by (induction rule: comma_semantic_surviving_delta_path.induct)
    (auto intro: comma_semantic_surviving_delta_path.intros simp: add.assoc)

corollary comma_semantic_surviving_cycle_repeats:
  assumes cycle: "comma_semantic_surviving_delta_path rank 314 q q 924"
  shows "comma_semantic_surviving_delta_path rank (k*314) q q (k*924)"
proof (induction k)
  case 0
  then show ?case by (simp add: comma_semantic_surviving_delta_path.empty)
next
  case (Suc k)
  have "comma_semantic_surviving_delta_path rank (k*314+314) q q (k*924+924)"
    by (rule comma_semantic_surviving_delta_path_append[OF Suc.IH cycle])
  then show ?case by (simp add: algebra_simps)
qed

theorem comma_semantic_surviving_delta_path_literal:
  assumes path: "comma_semantic_surviving_delta_path rank steps q final_state delta"
    and closed: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      set (comma_semantic_total_children q) \<subseteq> {r. comma_boundary_valid r}"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>weight\<ge>steps. comma_literal_path weight
      (comma_boundary_value q p) (comma_boundary_value final_state (p+delta))"
  using path valid exponent phase
proof (induction arbitrary: p rule: comma_semantic_surviving_delta_path.induct)
  case (empty q)
  then show ?case by (auto intro: comma_literal_path.zero)
next
  case (step q a d target steps final_state rest)
  obtain head where head: "0<head"
      "comma_literal_path head (comma_boundary_value q p)
        (comma_boundary_value target (p+d))"
    using comma_semantic_macro_selected_literal_path(1)
      [OF step.hyps(1) step.prems step.hyps(2,3)] by blast
  have target: "comma_boundary_valid target"
    using closed[OF step.prems(1)] step.hyps(3) by blast
  have large: "5\<le>p+d" using step.prems(2) by arith
  have phase: "(p+d) mod 924 = snd (snd target)"
    by (rule comma_semantic_macro_selected_literal_path(2)
      [OF step.hyps(1) step.prems step.hyps(2,3)])
  obtain tail where tail: "steps\<le>tail"
      "comma_literal_path tail (comma_boundary_value target (p+d))
        (comma_boundary_value final_state (p+d+rest))"
    using step.IH[OF target large phase] by blast
  have path: "comma_literal_path (head+tail) (comma_boundary_value q p)
      (comma_boundary_value final_state (p+(d+rest)))"
    using comma_literal_path_append[OF head(2) tail(2)] by (simp add: add.assoc)
  have "Suc steps\<le>head+tail" using head(1) tail(1) by arith
  then show ?case using path by blast
qed


lemma comma_structural_descent_ranked_no_infinite_path:
  assumes cert: "comma_descent_witness children states rank"
    and state: "q \<in> states"
    and ranked: "rank q = Some n"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> 'a. path 0=q \<and>
    (\<forall>j. path (Suc j) \<in> set (children (path j))))"
  by (rule comma_termination_excludes_infinite_path
    [OF comma_descent_ranked_state_terminates[OF cert state ranked]])

lemma comma_structural_descent_unique_survivor:
  assumes cert: "comma_descent_witness children states rank"
    and state: "q \<in> states"
    and live: "rank q = None"
  shows "\<exists>!r. r \<in> set (children q) \<and> r \<in> states \<and>
    rank r = None"
  by (rule comma_descent_witness_unranked_child[OF cert state live])

lemma comma_structural_descent_survivor_path_lift:
  assumes edge: "survivor \<in> set (children q)"
    and survivor_path: "path 0=survivor"
    and path_edges: "\<And>j. path (Suc j) \<in> set (children (path j))"
  shows "\<exists>lifted :: nat \<Rightarrow> 'a. lifted 0=q \<and>
    (\<forall>j. lifted (Suc j) \<in> set (children (lifted j)))"
proof -
  let ?lifted = "\<lambda>j. case j of 0 \<Rightarrow> q | Suc k \<Rightarrow> path k"
  have initial: "?lifted 0=q" by simp
  have edges: "\<forall>j. ?lifted (Suc j) \<in> set (children (?lifted j))"
  proof (intro allI)
    fix j
    show "?lifted (Suc j) \<in> set (children (?lifted j))"
    proof (cases j)
      case 0
      then show ?thesis using edge survivor_path by simp
    next
      case (Suc k)
      then show ?thesis using path_edges[of k] by simp
    qed
  qed
  show ?thesis by (rule exI[of _ ?lifted]) (use initial edges in blast)
qed

text \<open>A terminating semantic child tree excludes an infinite physical
path, independently of how the terminating tree was certified.  The prefix to
the next ordered fork retains its physical weight and exponent transport.\<close>

lemma comma_semantic_infinite_literal_has_child:
  assumes defined: "comma_semantic_macro_defined q"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
    and infinite: "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j)))"
  shows "\<exists>target p'. target \<in> set (comma_semantic_total_children q) \<and>
    5\<le>p' \<and> p' mod 924 = snd (snd target) \<and>
    (\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value target p' \<and>
      (\<forall>j. comma_child (path j) (path (Suc j))))"
proof -
  obtain path :: "nat \<Rightarrow> nat" where initial:
      "path 0=comma_boundary_value q p"
    and edges: "\<And>j. comma_child (path j) (path (Suc j))"
    using infinite by blast
  show ?thesis
  proof (cases "comma_semantic_total_macro q")
    case (Comma_Landmine_At d)
    obtain weight terminal where prefix:
        "comma_unique_literal_path weight (comma_boundary_value q p) terminal"
      and stop: "\<nexists>v. comma_child terminal v"
      using comma_semantic_macro_unique_landmine_prefix
        [OF defined valid exponent phase Comma_Landmine_At] by blast
    have actual: "comma_literal_path weight (comma_boundary_value q p) (path weight)"
      using comma_infinite_literal_prefix[where path=path and n=weight, OF edges] initial by simp
    have "path weight = terminal"
      by (rule comma_unique_literal_path_endpoint[OF prefix actual])
    then show ?thesis using stop edges[of weight] by simp
  next
    case (Comma_Fork_At a d)
    obtain weight terminal where prefix:
        "comma_unique_literal_path weight (comma_boundary_value q p) terminal"
      and children: "\<forall>v. comma_child terminal v \<longleftrightarrow>
        v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d)"
      using comma_semantic_macro_unique_fork_prefix
        [OF defined valid exponent phase Comma_Fork_At] by blast
    have actual: "comma_literal_path weight (comma_boundary_value q p) (path weight)"
      using comma_infinite_literal_prefix[where path=path and n=weight, OF edges] initial by simp
    have terminal: "path weight = terminal"
      by (rule comma_unique_literal_path_endpoint[OF prefix actual])
    have alternatives: "path (Suc weight) = comma_near_boundary a (p+d) \<or>
        path (Suc weight) = comma_zero_boundary a (p+d)"
      using edges[of weight] children terminal by blast
    have target_exists: "\<exists>target. target \<in> set (comma_semantic_total_children q) \<and>
        path (Suc weight) = comma_boundary_value target (p+d)"
    proof (cases "path (Suc weight) = comma_near_boundary a (p+d)")
      case True
      show ?thesis
        by (rule exI[of _ "(Comma_N,a,(snd (snd q)+d) mod 924)"])
          (use True in \<open>simp add: comma_semantic_total_children_def Comma_Fork_At
            comma_boundary_value_def comma_near_boundary_def\<close>)
    next
      case False
      have zero: "path (Suc weight) = comma_zero_boundary a (p+d)"
        using alternatives False by blast
      show ?thesis
        by (rule exI[of _ "(Comma_Z,a,(snd (snd q)+d) mod 924)"])
          (use zero in \<open>simp add: comma_semantic_total_children_def Comma_Fork_At
            comma_boundary_value_def comma_zero_boundary_def\<close>)
    qed
    obtain target where child: "target \<in> set (comma_semantic_total_children q)"
      and successor: "path (Suc weight) = comma_boundary_value target (p+d)"
      using target_exists by blast
    have next_phase: "(p+d) mod 924 = snd (snd target)"
      by (rule comma_semantic_macro_selected_literal_path(2)
        [OF defined valid exponent phase Comma_Fork_At child])
    have tail: "\<exists>tail :: nat \<Rightarrow> nat.
        tail 0 = comma_boundary_value target (p+d) \<and>
        (\<forall>j. comma_child (tail j) (tail (Suc j)))"
      by (rule exI[of _ "\<lambda>j. path (Suc weight+j)"])
        (use successor edges in simp)
    have "5\<le>p+d" using exponent by arith
    then show ?thesis using child next_phase tail by blast
  qed
qed

theorem comma_semantic_terminating_no_infinite_literal_path:
  assumes defined_all: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and closed: "\<And>q r. comma_boundary_valid q \<Longrightarrow>
      r \<in> set (comma_semantic_total_children q) \<Longrightarrow> comma_boundary_valid r"
    and terminates: "comma_all_branches_terminate comma_semantic_total_children q"
    and valid: "comma_boundary_valid q" and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
  using terminates valid exponent phase
proof (induction arbitrary: p rule: comma_all_branches_terminate.induct)
  case (terminal q)
  show ?case
    using comma_semantic_infinite_literal_has_child
      [OF defined_all[OF terminal.prems(1)] terminal.prems] terminal.hyps by auto
next
  case (branch q)
  show ?case
  proof
    assume infinite: "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j)))"
    obtain target p' where child: "target \<in> set (comma_semantic_total_children q)"
      and exponent: "5\<le>p'" and phase: "p' mod 924 = snd (snd target)"
      and infinite: "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value target p' \<and>
        (\<forall>j. comma_child (path j) (path (Suc j)))"
      using comma_semantic_infinite_literal_has_child
        [OF defined_all[OF branch.prems(1)] branch.prems infinite] by blast
    have valid: "comma_boundary_valid target" by (rule closed[OF branch.prems(1) child])
    have "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value target p' \<and>
        (\<forall>j. comma_child (path j) (path (Suc j))))"
      by (rule branch.IH[OF child valid exponent phase])
    then show False using infinite by contradiction
  qed
qed

theorem comma_structural_loser_no_infinite_literal_path:
  assumes checked: "comma_future_structural_witness rank"
    and valid: "comma_boundary_valid q" and ranked: "rank q=Some n"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
proof -
  have cert: "comma_descent_witness comma_semantic_total_children (set comma_boundary_states) rank"
    by (rule comma_future_structural_descent[OF checked])
  have state: "q \<in> set comma_boundary_states"
    using valid by (simp add: comma_boundary_states_set)
  have terminated: "comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_descent_ranked_state_terminates[OF cert state ranked])
  have closed: "\<And>q r. comma_boundary_valid q \<Longrightarrow>
      r \<in> set (comma_semantic_total_children q) \<Longrightarrow> comma_boundary_valid r"
    using comma_descent_witness_closed[OF cert]
    by (auto simp: comma_boundary_states_set)
  show ?thesis by (rule comma_semantic_terminating_no_infinite_literal_path
    [OF comma_future_structural_defined[OF checked] closed terminated valid exponent phase])
qed

text \<open>Infinitude needs a closed surviving set, not a census of its
cycle. Induction extends any admitted survivor by one complete macro with
strictly positive literal weight. Actual exponents are transported on each
edge; no equality of absolute endpoints or weights is assumed.\<close>

lemma comma_structural_survivor_literal_prefix:
  assumes checked: "comma_future_structural_witness rank"
    and valid: "comma_boundary_valid q" and live: "rank q=None"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<exists>weight\<ge>n. \<exists>target.
    comma_literal_path weight (comma_boundary_value q p) target"
  using valid live exponent phase
proof (induction n arbitrary: q p)
  case 0
  show ?case by (auto intro: comma_literal_path.zero)
next
  case (Suc n)
  have cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    by (rule comma_future_structural_descent[OF checked])
  have state: "q\<in>set comma_boundary_states"
    using Suc.prems(1) by (simp add: comma_boundary_states_set)
  obtain child where edge: "child\<in>set (comma_semantic_total_children q)"
    and child_state: "child\<in>set comma_boundary_states"
    and child_live: "rank child=None"
    using comma_descent_witness_unranked_child[OF cert state Suc.prems(2)] by blast
  have child_valid: "comma_boundary_valid child"
    using child_state by (simp add: comma_boundary_states_set)
  have defined: "comma_semantic_macro_defined q"
    by (rule comma_future_structural_defined[OF checked Suc.prems(1)])
  obtain a d where outcome: "comma_semantic_total_macro q=Comma_Fork_At a d"
    using edge by (cases "comma_semantic_total_macro q")
      (auto simp: comma_semantic_total_children_def)
  obtain weight where positive: "0<weight"
    and prefix: "comma_literal_path weight (comma_boundary_value q p)
      (comma_boundary_value child (p+d))"
    using comma_semantic_macro_selected_literal_path(1)
      [OF defined Suc.prems(1,3,4) outcome edge] by blast
  have next_phase: "(p+d) mod 924=snd (snd child)"
    by (rule comma_semantic_macro_selected_literal_path(2)
      [OF defined Suc.prems(1,3,4) outcome edge])
  have next_exponent: "5\<le>p+d" using Suc.prems(3) by arith
  obtain tail target where bound: "n\<le>tail"
    and suffix: "comma_literal_path tail (comma_boundary_value child (p+d)) target"
    using Suc.IH[OF child_valid child_live next_exponent next_phase] by blast
  have path: "comma_literal_path (weight+tail) (comma_boundary_value q p) target"
    by (rule comma_literal_path_append[OF prefix suffix])
  have "Suc n\<le>weight+tail" using positive bound by arith
  then show ?case using path by blast
qed

theorem comma_structural_survivor_infinite_literal_path:
  assumes "comma_future_structural_witness rank"
    "comma_boundary_valid q" "rank q=None"
    "5\<le>p" "p mod 924=snd (snd q)"
  shows "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
proof -
  have "comma_literal_unbounded (comma_boundary_value q p)"
    unfolding comma_literal_unbounded_def
    using comma_structural_survivor_literal_prefix[OF assms] by blast
  then show ?thesis by (rule comma_literal_unbounded_infinite_path)
qed

text \<open>
The existing weighted literal bridge needs only child closure from the
certificate.  This corollary keeps that transport available without importing
the exact-rank witness.  The cycle itself remains an explicit premise.
\<close>

theorem comma_structural_descent_cycle_literal_returns:
  assumes cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    and cycle: "comma_semantic_surviving_delta_path rank 314 q q 924"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>weight\<ge>k*314. comma_literal_path weight
    (comma_boundary_value q p) (comma_boundary_value q (p+k*924))"
proof -
  have closed: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      set (comma_semantic_total_children q) \<subseteq> {r. comma_boundary_valid r}"
  proof -
    fix q assume q_valid: "comma_boundary_valid q"
    have state: "q \<in> set comma_boundary_states"
      using q_valid by (simp add: comma_boundary_states_set)
    have state_children: "set (comma_semantic_total_children q) \<subseteq>
        set comma_boundary_states"
      by (rule comma_descent_witness_closed[OF cert state])
    show "set (comma_semantic_total_children q) \<subseteq>
        {r. comma_boundary_valid r}"
      using state_children by (simp only: comma_boundary_states_set)
  qed
  show ?thesis
    by (rule comma_semantic_surviving_delta_path_literal
      [OF comma_semantic_surviving_cycle_repeats[OF cycle] closed valid exponent phase])
qed

theorem comma_structural_descent_cycle_unbounded:
  assumes cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    and cycle: "comma_semantic_surviving_delta_path rank 314 q q 924"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "comma_literal_unbounded (comma_boundary_value q p)"
  unfolding comma_literal_unbounded_def
proof (intro allI)
  fix bound
  obtain weight where large: "bound*314\<le>weight"
    and path: "comma_literal_path weight
      (comma_boundary_value q p) (comma_boundary_value q (p+bound*924))"
    using comma_structural_descent_cycle_literal_returns
      [OF cert cycle valid exponent phase, where k=bound] by blast
  have "bound\<le>weight" using large by arith
  then show "\<exists>weight\<ge>bound. \<exists>target.
      comma_literal_path weight (comma_boundary_value q p) target"
    using path by blast
qed

corollary comma_structural_descent_cycle_infinite_literal_path:
  assumes cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    and cycle: "comma_semantic_surviving_delta_path rank 314 q q 924"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
  by (rule comma_literal_unbounded_infinite_path
    [OF comma_structural_descent_cycle_unbounded[OF assms]])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_structural_loser_no_infinite_literal_path
      comma_structural_survivor_literal_prefix
      comma_structural_survivor_infinite_literal_path
      comma_structural_descent_ranked_no_infinite_path
      comma_structural_descent_unique_survivor
      comma_structural_descent_survivor_path_lift
      comma_structural_descent_cycle_literal_returns
      comma_structural_descent_cycle_unbounded
      comma_structural_descent_cycle_infinite_literal_path})
    then () else error "Structural comma descent lift depends on an oracle";
\<close>


ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "structural descent fuel dependencies"
    (Comma_Proof_Dependency_Audit.fuel_forest_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_structural_loser_no_infinite_literal_path
      comma_structural_survivor_literal_prefix
      comma_structural_survivor_infinite_literal_path
      comma_structural_descent_ranked_no_infinite_path
      comma_structural_descent_unique_survivor
      comma_structural_descent_survivor_path_lift
      comma_structural_descent_cycle_literal_returns
      comma_structural_descent_cycle_unbounded
      comma_structural_descent_cycle_infinite_literal_path};
\<close>

end
