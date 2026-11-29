theory Comma_Symbolic_Future_Elimination
  imports Comma_Symbolic_Future_Graph
begin

text \<open>An elimination list is a proof certificate, not a field in a
Future class. Each removed vertex has no successor among the vertices still
present; a fully removed finite graph cannot contain a directed cycle.\<close>

fun comma_future_eliminates ::
  "('a \<times> 'a) set \<Rightarrow> 'a set \<Rightarrow> 'a list \<Rightarrow> bool" where
  "comma_future_eliminates edges remaining [] = (remaining = {})"
| "comma_future_eliminates edges remaining (q # rest) =
    (q \<in> remaining \<and> (\<forall>r\<in>remaining. (r,q) \<notin> edges) \<and>
      comma_future_eliminates edges (remaining - {q}) rest)"

lemma comma_future_elimination_minimal:
  assumes cert: "comma_future_eliminates edges remaining order"
    and nonempty: "Q \<inter> remaining \<noteq> {}"
  shows "\<exists>q\<in>Q \<inter> remaining. \<forall>r\<in>Q \<inter> remaining. (r,q) \<notin> edges"
  using cert nonempty
proof (induction order arbitrary: remaining)
  case Nil
  then show ?case by simp
next
  case (Cons q rest)
  have q: "q \<in> remaining" and sink: "\<forall>r\<in>remaining. (r,q) \<notin> edges"
    and tail: "comma_future_eliminates edges (remaining - {q}) rest"
    using Cons.prems(1) by simp_all
  show ?case
  proof (cases "q \<in> Q")
    case True
    then show ?thesis using q sink by blast
  next
    case False
    have "Q \<inter> (remaining - {q}) \<noteq> {}"
      using Cons.prems(2) False by blast
    then obtain x where x: "x \<in> Q \<inter> (remaining - {q})"
      and minimal: "\<forall>r\<in>Q \<inter> (remaining - {q}). (r,x) \<notin> edges"
      using Cons.IH[OF tail] by blast
    show ?thesis using x minimal False by blast
  qed
qed

theorem comma_future_elimination_acyclic:
  fixes edges :: "('a \<times> 'a) set"
  assumes cert: "comma_future_eliminates edges remaining order"
    and bounded: "edges \<subseteq> remaining \<times> remaining"
  shows "acyclic edges"
proof (rule wf_acyclic, unfold wf_eq_minimal, intro allI impI)
  fix Q :: "'a set" and x :: 'a
  assume x: "x \<in> Q"
  show "\<exists>z\<in>Q. \<forall>y. (y,z) \<in> edges \<longrightarrow> y \<notin> Q"
  proof (cases "Q \<inter> remaining = {}")
    case True
    then show ?thesis using x bounded by blast
  next
    case False
    obtain z where z: "z \<in> Q \<inter> remaining"
      and minimal: "\<forall>r\<in>Q \<inter> remaining. (r,z) \<notin> edges"
      using comma_future_elimination_minimal[OF cert False] by blast
    then show ?thesis using bounded by blast
  qed
qed

end
