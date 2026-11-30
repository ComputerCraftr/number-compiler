theory Comma_Literal_Unique
  imports Comma_Arithmetic.Comma_Literal_Path
begin

text \<open>A unique path records all children at each preceding point, while
leaving the terminal point unrestricted. This distinguishes arrival at a fork
from choosing either of its children.\<close>

inductive comma_unique_literal_path ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  zero: "comma_unique_literal_path 0 k k"
| step: "(\<And>v. comma_child k v \<longleftrightarrow> v = next) \<Longrightarrow>
    comma_unique_literal_path n next target \<Longrightarrow>
    comma_unique_literal_path (Suc n) k target"

lemma comma_unique_literal_path_append:
  assumes "comma_unique_literal_path n source middle"
    "comma_unique_literal_path m middle target"
  shows "comma_unique_literal_path (n + m) source target"
  using assms
  by (induction arbitrary: m target rule: comma_unique_literal_path.induct)
    (auto intro: comma_unique_literal_path.intros)

lemma comma_unique_literal_path_literal:
  assumes "comma_unique_literal_path n source target"
  shows "comma_literal_path n source target"
  using assms by (induction rule: comma_unique_literal_path.induct)
    (auto intro: comma_literal_path.intros)

lemma comma_unique_literal_path_endpoint:
  assumes "comma_unique_literal_path n source target"
    "comma_literal_path n source other"
  shows "other = target"
  using assms
proof (induction arbitrary: other rule: comma_unique_literal_path.induct)
  case (zero k)
  then show ?case by (cases rule: comma_literal_path.cases) auto
next
  case (step k successor n target)
  from step.prems obtain first where first:
    "comma_child k first" "comma_literal_path n first other"
    by (cases rule: comma_literal_path.cases) auto
  have "first = successor" using step.hyps(1) first(1) by blast
  then show ?case using step.IH first(2) by simp
qed

text \<open>A certified unique path supplies the same uniquely
determined endpoint at every shorter literal prefix.\<close>

lemma comma_unique_literal_path_prefix:
  assumes unique: "comma_unique_literal_path total_steps source endpoint"
    and bound: "n \<le> total_steps"
  shows "\<exists>middle. comma_unique_literal_path n source middle"
  using unique bound
proof (induction n arbitrary: total_steps source endpoint)
  case 0
  show ?case
    by (intro exI[of _ source]) (simp add: comma_unique_literal_path.zero)
next
  case (Suc n)
  obtain total_tail where total_eq: "total_steps = Suc total_tail"
    using Suc.prems(2) by (cases total_steps) auto
  have bound_tail: "n \<le> total_tail"
    using Suc.prems(2) total_eq by simp
  obtain successor_value where first:
      "(\<And>v. comma_child source v \<longleftrightarrow> v = successor_value)"
    and suffix: "comma_unique_literal_path total_tail successor_value endpoint"
    using Suc.prems(1) total_eq
    by (cases rule: comma_unique_literal_path.cases) auto
  obtain middle where prefix:
      "comma_unique_literal_path n successor_value middle"
    using Suc.IH[OF suffix bound_tail] by blast
  show ?case
    by (intro exI[of _ middle])
      (rule comma_unique_literal_path.step[OF first prefix])
qed

lemma comma_unique_literal_path_from_points:
  assumes edges: "\<And>j v. j < n \<Longrightarrow>
    (comma_child (point j) v \<longleftrightarrow> v = point (Suc j))"
  shows "comma_unique_literal_path n (point 0) (point n)"
  using edges
proof (induction n arbitrary: point)
  case 0
  then show ?case by (simp add: comma_unique_literal_path.zero)
next
  case (Suc n)
  have suffix_edges: "comma_child (point (Suc j)) v \<longleftrightarrow>
      v = point (Suc (Suc j))" if "j < n" for j v
    using Suc.prems[of "Suc j" v] that by simp
  have suffix: "comma_unique_literal_path n (point 1) (point (Suc n))"
    using Suc.IH[where point="\<lambda>j. point (Suc j)", OF suffix_edges] by (simp add: One_nat_def)
  have first: "comma_child (point 0) v \<longleftrightarrow> v = point 1" for v
    using Suc.prems[of 0 v] by (simp add: One_nat_def)
  show ?case using comma_unique_literal_path.step[OF first suffix] .
qed

ML \<open>
  val checked = @{thms comma_unique_literal_path_append comma_unique_literal_path_literal
    comma_unique_literal_path_endpoint comma_unique_literal_path_prefix comma_unique_literal_path_from_points};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in literal unique path";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped literal unique path proof" else ();
\<close>

end
