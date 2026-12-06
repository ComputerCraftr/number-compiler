theory Comma_Semantic_Literal_Bridge
  imports Comma_Chart_Fragment.Comma_Chart_Fragment
    Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
begin

lemma comma_semantic_prefix_unique_literal:
  assumes prefix: "comma_round_weighted_prefix p r n source terminal weight"
    and phase: "r mod 924 = p mod 924"
    and exponent: "5 \<le> p"
  shows "comma_unique_literal_path weight
    (comma_chart_value p source) (comma_chart_value p terminal)"
  using prefix
proof (induction n arbitrary: source weight)
  case 0
  then show ?case by (auto intro: comma_unique_literal_path.zero)
next
  case (Suc n)
  obtain successor local_weight rest where move:
    "comma_weighted_step (r mod 924) source = Comma_WNext successor local_weight"
    and tail: "comma_round_weighted_prefix p r n successor terminal rest"
    and weight: "weight = comma_chart_weight_value p local_weight + rest"
    using Suc.prems by (simp only: comma_round_weighted_prefix_simps; blast)
  have first: "comma_unique_literal_path (comma_chart_weight_value p local_weight)
    (comma_chart_value p source) (comma_chart_value p successor)"
    by (rule comma_source_chart_unique_path[OF exponent])
      (use move in \<open>simp only: phase\<close>)
  have rest: "comma_unique_literal_path rest
    (comma_chart_value p successor) (comma_chart_value p terminal)"
    by (rule Suc.IH[OF tail])
  show ?case using comma_unique_literal_path_append[OF first rest]
    by (simp only: weight)
qed

lemma comma_semantic_round_unique_literal:
  assumes weighted: "comma_semantic_weighted_round p r source outcome weight terminal"
    and phase: "r mod 924 = p mod 924"
    and exponent: "5 \<le> p"
  shows "comma_unique_literal_path weight
    (comma_chart_value p source) (comma_chart_value p terminal)"
  using weighted phase exponent
proof (induction rule: comma_semantic_weighted_round.induct)
  case (fork r source n terminal a d p weight)
  show ?case by (rule comma_semantic_prefix_unique_literal[OF fork.hyps(2) fork.prems])
next
  case (landmine r source n terminal d p weight)
  show ?case by (rule comma_semantic_prefix_unique_literal[OF landmine.hyps(2) landmine.prems])
next
  case (crossing r source n intermediate target p first outcome rest terminal)
  have prefix: "comma_unique_literal_path first
    (comma_chart_value p source) (comma_chart_value p intermediate)"
    by (rule comma_semantic_prefix_unique_literal[OF crossing.hyps(2) crossing.prems])
  have move: "comma_finite_step (r mod 924) intermediate = Comma_Next target"
    and cross: "comma_round_crossing intermediate target"
    using comma_round_close_refines_trace[OF crossing.hyps(1)] by simp_all
  have step: "comma_weighted_step (p mod 924) intermediate =
    Comma_WNext target (Comma_Chart_Weight 0 0 1 1)"
    using comma_round_crossing_weight_unit[OF move cross] by (simp only: crossing.prems(1))
  have edge: "comma_unique_literal_path 1
    (comma_chart_value p intermediate) (comma_chart_value p target)"
    using comma_source_chart_unique_path[OF crossing.prems(2) step]
    by (simp only: comma_chart_weight_unit)
  have first_edge: "comma_unique_literal_path (first + 1)
    (comma_chart_value p source) (comma_chart_value p target)"
    by (rule comma_unique_literal_path_append[OF prefix edge])
  show ?case using comma_unique_literal_path_append[OF first_edge crossing.IH[OF crossing.prems]]
    by (simp only: add.assoc)
qed


lemma comma_weighted_fork_literal_children:
  assumes exponent: "5 \<le> p"
    and fork: "comma_weighted_step (p mod 924) terminal = Comma_WFork terminal a d"
  shows "comma_child (comma_chart_value p terminal) v \<longleftrightarrow>
    v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d)"
proof -
  obtain f h where terminal: "terminal = Comma_Near f d h"
    and valid: "1\<le>f" "f\<le>9" "1\<le>h" "h\<le>540"
    using fork by (cases terminal)
      (auto simp: comma_weighted_step_def Let_def split: if_splits)
  have step: "comma_finite_step (p mod 924) (Comma_Near f d h) = Comma_Fork a d"
    using fork by (simp add: terminal comma_finite_step_def)
  have sector: "comma_sector f (p+d) (comma_chart_value p (Comma_Near f d h))"
    by (rule comma_near_chart_checked_sector[OF valid(1,2) exponent valid(3,4)])
  have large: "2\<le>p+d" using exponent by arith
  have children: "comma_large_children f (p+d)
      (comma_chart_value p (Comma_Near f d h)) =
      [comma_near_boundary a (p+d),comma_zero_boundary a (p+d)]"
    by (rule comma_near_chart_fork(3)[OF sector large refl refl step])
  show ?thesis
    using comma_large_children_complete[OF sector large, of v]
    by (simp add: terminal children)
qed

lemma comma_semantic_macro_unique_fork_prefix:
  assumes defined: "comma_semantic_macro_defined q"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
    and outcome: "comma_semantic_total_macro q = Comma_Fork_At a d"
  shows "\<exists>weight terminal.
    comma_unique_literal_path weight (comma_boundary_value q p) terminal \<and>
    (\<forall>v. comma_child terminal v \<longleftrightarrow>
      v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d))"
proof -
  obtain result weight terminal where chosen:
      "comma_semantic_total_weighted_macro p q = (result,weight,terminal)"
    and semantic: "comma_semantic_weighted_macro p q result weight terminal"
    using comma_semantic_total_weighted_macro_correct
      [OF comma_semantic_macro_defined_weighted[OF defined exponent phase]] by blast
  have result: "result = Comma_Fork_At a d"
    using comma_semantic_total_weighted_macro_erasure[OF defined exponent phase]
      outcome chosen by simp
  have trace: "comma_semantic_weighted_round p (snd (snd q))
      (comma_finite_initial q) (Comma_Fork_At a d) weight terminal"
    using semantic result by (simp add: comma_semantic_weighted_macro_def)
  have unique: "comma_unique_literal_path weight
      (comma_boundary_value q p) (comma_chart_value p terminal)"
    using comma_semantic_round_unique_literal[OF trace _ exponent]
      comma_chart_initial_refines_boundary[OF valid, of p] phase by simp
  have finite: "comma_finite_step (p mod 924) terminal = Comma_Fork a d"
    using comma_semantic_weighted_round_terminal[OF trace] phase by simp
  obtain target where fork:
      "comma_weighted_step (p mod 924) terminal = Comma_WFork target a d"
    using finite by (cases "comma_weighted_step (p mod 924) terminal")
      (auto simp: comma_finite_step_def simp del: comma_weighted_step_def)
  have target: "target=terminal"
    using fork by (cases terminal) (auto simp: comma_weighted_step_def Let_def split: if_splits)
  have children: "\<forall>v. comma_child (comma_chart_value p terminal) v \<longleftrightarrow>
      v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d)"
    using comma_weighted_fork_literal_children[OF exponent] fork target by blast
  show ?thesis using unique children by blast
qed

theorem comma_semantic_macro_selected_literal_path:
  assumes defined: "comma_semantic_macro_defined q"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
    and outcome: "comma_semantic_total_macro q = Comma_Fork_At a d"
    and selected: "target \<in> set (comma_semantic_total_children q)"
  shows "\<exists>weight>0. comma_literal_path weight (comma_boundary_value q p)
      (comma_boundary_value target (p+d))"
    and "(p+d) mod 924 = snd (snd target)"
proof -
  have targets: "target = (Comma_N,a,(snd (snd q)+d) mod 924) \<or>
      target = (Comma_Z,a,(snd (snd q)+d) mod 924)"
    using selected by (simp add: comma_semantic_total_children_def outcome)
  obtain weight terminal where unique:
      "comma_unique_literal_path weight (comma_boundary_value q p) terminal"
    and children: "\<forall>v. comma_child terminal v \<longleftrightarrow>
      v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d)"
    using comma_semantic_macro_unique_fork_prefix[OF defined valid exponent phase outcome]
    by blast
  have boundary: "comma_boundary_value target (p+d) = comma_near_boundary a (p+d) \<or>
      comma_boundary_value target (p+d) = comma_zero_boundary a (p+d)"
    using targets by (auto simp: comma_boundary_value_def
      comma_near_boundary_def comma_zero_boundary_def)
  have edge: "comma_child terminal (comma_boundary_value target (p+d))"
    by (rule iffD2[OF spec[OF children, of "comma_boundary_value target (p+d)"] boundary])
  have "comma_literal_path (Suc weight) (comma_boundary_value q p)
      (comma_boundary_value target (p+d))"
    by (rule comma_literal_path_snoc[OF comma_unique_literal_path_literal[OF unique] edge])
  then show "\<exists>weight>0. comma_literal_path weight (comma_boundary_value q p)
      (comma_boundary_value target (p+d))" by blast
  have "(p+d) mod 924 = ((p mod 924)+d) mod 924"
    by (rule mod_add_left_eq[symmetric])
  also have "... = (snd (snd q)+d) mod 924"
    by (simp only: phase)
  also have "... = snd (snd target)"
    using targets by auto
  finally show "(p+d) mod 924 = snd (snd target)" .
qed

lemma comma_weighted_landmine_no_literal_child:
  assumes exponent: "5\<le>p"
    and stop: "comma_weighted_step (p mod 924) terminal = Comma_WLandmine terminal d"
  shows "\<nexists>v. comma_child (comma_chart_value p terminal) v"
proof -
  obtain f h where terminal: "terminal = Comma_Near f d h"
    and valid: "1\<le>f" "f\<le>9" "1\<le>h" "h\<le>540"
    using stop by (cases terminal)
      (auto simp: comma_weighted_step_def Let_def split: if_splits)
  have step: "comma_finite_step (p mod 924) (Comma_Near f d h) = Comma_Landmine d"
    using stop by (simp add: terminal comma_finite_step_def)
  have sector: "comma_sector f (p+d) (comma_chart_value p (Comma_Near f d h))"
    by (rule comma_near_chart_checked_sector[OF valid(1,2) exponent valid(3,4)])
  have large: "2\<le>p+d" using exponent by arith
  show ?thesis using comma_near_chart_landmine(2)[OF sector large refl refl step]
    by (simp add: terminal)
qed

lemma comma_semantic_macro_unique_landmine_prefix:
  assumes defined: "comma_semantic_macro_defined q"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
    and outcome: "comma_semantic_total_macro q = Comma_Landmine_At d"
  shows "\<exists>weight terminal.
    comma_unique_literal_path weight (comma_boundary_value q p) terminal \<and>
    (\<nexists>v. comma_child terminal v)"
proof -
  obtain result weight terminal where chosen:
      "comma_semantic_total_weighted_macro p q = (result,weight,terminal)"
    and semantic: "comma_semantic_weighted_macro p q result weight terminal"
    using comma_semantic_total_weighted_macro_correct
      [OF comma_semantic_macro_defined_weighted[OF defined exponent phase]] by blast
  have result: "result = Comma_Landmine_At d"
    using comma_semantic_total_weighted_macro_erasure[OF defined exponent phase]
      outcome chosen by simp
  have trace: "comma_semantic_weighted_round p (snd (snd q))
      (comma_finite_initial q) (Comma_Landmine_At d) weight terminal"
    using semantic result by (simp add: comma_semantic_weighted_macro_def)
  have unique: "comma_unique_literal_path weight
      (comma_boundary_value q p) (comma_chart_value p terminal)"
    using comma_semantic_round_unique_literal[OF trace _ exponent]
      comma_chart_initial_refines_boundary[OF valid, of p] phase by simp
  have finite: "comma_finite_step (p mod 924) terminal = Comma_Landmine d"
    using comma_semantic_weighted_round_terminal[OF trace] phase by simp
  obtain target where stop:
      "comma_weighted_step (p mod 924) terminal = Comma_WLandmine target d"
    using finite by (cases "comma_weighted_step (p mod 924) terminal")
      (auto simp: comma_finite_step_def simp del: comma_weighted_step_def)
  have target: "target=terminal"
    using stop by (cases terminal) (auto simp: comma_weighted_step_def Let_def split: if_splits)
  have no_child: "\<nexists>v. comma_child (comma_chart_value p terminal) v"
    using comma_weighted_landmine_no_literal_child[OF exponent] stop target by blast
  show ?thesis using unique no_child by blast
qed

theorem comma_semantic_descending_loser_no_infinite_literal_path:
  assumes defined_all: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and lower: "\<And>q n child. comma_boundary_valid q \<Longrightarrow> rank q=Some n \<Longrightarrow>
      child\<in>set (comma_semantic_total_children q) \<Longrightarrow>
      comma_boundary_valid child \<and> (\<exists>m<n. rank child=Some m)"
    and valid: "comma_boundary_valid q" and ranked: "rank q = Some (n::nat)"
    and exponent: "5\<le>p" and phase: "p mod 924 = snd (snd q)"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat.
    path 0 = comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
  using valid ranked exponent phase
proof (induction n arbitrary: q p rule: less_induct)
  case (less n)
  have defined: "comma_semantic_macro_defined q"
    by (rule defined_all[OF less.prems(1)])
  show ?case
  proof
    assume "\<exists>path :: nat \<Rightarrow> nat.
      path 0 = comma_boundary_value q p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j)))"
    then obtain path :: "nat \<Rightarrow> nat" where initial:
        "path 0 = comma_boundary_value q p"
      and edges: "\<And>j. comma_child (path j) (path (Suc j))" by blast
    show False
    proof (cases "comma_semantic_total_macro q")
      case (Comma_Landmine_At d)
      obtain weight terminal where prefix:
          "comma_unique_literal_path weight (comma_boundary_value q p) terminal"
        and stop: "\<nexists>v. comma_child terminal v"
        using comma_semantic_macro_unique_landmine_prefix
          [OF defined less.prems(1,3,4) Comma_Landmine_At] by blast
      have actual: "comma_literal_path weight (comma_boundary_value q p) (path weight)"
        using comma_infinite_literal_prefix[where path=path and n=weight, OF edges] initial by simp
      have "path weight = terminal"
        by (rule comma_unique_literal_path_endpoint[OF prefix actual])
      then show False using stop edges[of weight] by simp
    next
      case (Comma_Fork_At a d)
      obtain weight terminal where prefix:
          "comma_unique_literal_path weight (comma_boundary_value q p) terminal"
        and children: "\<forall>v. comma_child terminal v \<longleftrightarrow>
          v = comma_near_boundary a (p+d) \<or> v = comma_zero_boundary a (p+d)"
        using comma_semantic_macro_unique_fork_prefix
          [OF defined less.prems(1,3,4) Comma_Fork_At] by blast
      have actual: "comma_literal_path weight (comma_boundary_value q p) (path weight)"
        using comma_infinite_literal_prefix[where path=path and n=weight, OF edges] initial by simp
      have terminal: "path weight = terminal"
        by (rule comma_unique_literal_path_endpoint[OF prefix actual])
      have literal_child: "comma_child terminal (path (Suc weight))"
        using edges[of weight] by (simp only: terminal)
      have alternatives: "path (Suc weight) = comma_near_boundary a (p+d) \<or>
          path (Suc weight) = comma_zero_boundary a (p+d)"
        by (rule iffD1[OF spec[OF children, of "path (Suc weight)"] literal_child])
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
        and successor_value: "path (Suc weight) = comma_boundary_value target (p+d)"
        using target_exists by blast
      obtain m where below: "m<n" and ranked: "rank target = Some m"
        using lower[OF less.prems(1,2) child] by blast
      have valid: "comma_boundary_valid target"
        using lower[OF less.prems(1,2) child] by blast
      have exponent: "5\<le>p+d" using less.prems(3) by arith
      have phase: "(p+d) mod 924 = snd (snd target)"
        by (rule comma_semantic_macro_selected_literal_path(2)
          [OF defined less.prems(1,3,4) Comma_Fork_At child])
      have impossible: "\<not>(\<exists>tail :: nat \<Rightarrow> nat.
        tail 0 = comma_boundary_value target (p+d) \<and>
        (\<forall>j. comma_child (tail j) (tail (Suc j))))"
        by (rule less.IH[OF below valid ranked exponent phase])
      have "\<exists>tail :: nat \<Rightarrow> nat.
        tail 0 = comma_boundary_value target (p+d) \<and>
        (\<forall>j. comma_child (tail j) (tail (Suc j)))"
        by (rule exI[of _ "\<lambda>j. path (Suc weight+j)"])
          (use successor_value edges in simp)
      then show False using impossible by contradiction
    qed
  qed
qed

ML \<open>
  val semantic_literal_authority =
    @{thms comma_semantic_prefix_unique_literal comma_semantic_round_unique_literal
      comma_semantic_macro_unique_fork_prefix comma_semantic_macro_selected_literal_path
      comma_semantic_macro_unique_landmine_prefix
      comma_semantic_descending_loser_no_infinite_literal_path};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Semantic literal bridge"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) semantic_literal_authority;
  val _ = Comma_Proof_Dependency_Audit.require_expected_paths @{context} "Semantic literal bridge"
    ["comma_semantic_total_weighted_macro_correct"] semantic_literal_authority;
\<close>

end
