theory Comma_Return_Path
  imports Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
begin

text \<open>Ordered semantic return paths retain their exact exponent gain and
physical witness. No finite-round executor is required by these facts.\<close>

inductive comma_return_path ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow> comma_boundary_state \<Rightarrow> nat \<Rightarrow> bool" where
  empty: "comma_boundary_valid q \<Longrightarrow> comma_return_path 0 q q 0"
| step: "comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q \<Longrightarrow>
    comma_semantic_total_macro q=Comma_Fork_At a d \<Longrightarrow>
    target\<in>set (comma_semantic_total_children q) \<Longrightarrow>
    comma_return_path n target final_state delta \<Longrightarrow>
    comma_return_path (Suc n) q final_state (d+delta)"

lemma comma_return_path_valid:
  "comma_return_path n q target delta \<Longrightarrow> comma_boundary_valid q"
  by (erule comma_return_path.cases) auto

lemma comma_return_path_append:
  assumes "comma_return_path n q middle a" "comma_return_path m middle target b"
  shows "comma_return_path (n+m) q target (a+b)"
  using assms by (induction rule: comma_return_path.induct)
    (auto intro: comma_return_path.intros simp: add.assoc)

lemma comma_return_path_repeat:
  assumes return: "comma_return_path n q q delta"
  shows "comma_return_path (k*n) q q (k*delta)"
proof (induction k)
  case 0
  show ?case using comma_return_path_valid[OF return]
    by (simp add: comma_return_path.empty)
next
  case (Suc k)
  show ?case using comma_return_path_append[OF Suc.IH return] by (simp add: add.commute)
qed

lemma comma_return_path_literal:
  assumes path: "comma_return_path n q target delta"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<exists>weight\<ge>n. comma_literal_path weight
    (comma_boundary_value q p) (comma_boundary_value target (p+delta))"
  using path exponent phase
proof (induction arbitrary: p rule: comma_return_path.induct)
  case (empty q)
  show ?case by (auto intro: comma_literal_path.zero)
next
  case (step q a d middle n target delta)
  obtain head where positive: "0<head" and head:
    "comma_literal_path head (comma_boundary_value q p)
      (comma_boundary_value middle (p+d))"
    using comma_semantic_macro_selected_literal_path(1)
      [OF step.hyps(2,1) step.prems step.hyps(3,4)] by blast
  have phase: "(p+d) mod 924=snd (snd middle)"
    by (rule comma_semantic_macro_selected_literal_path(2)
      [OF step.hyps(2,1) step.prems step.hyps(3,4)])
  have large: "5\<le>p+d" using step.prems(1) by arith
  obtain tail where bound: "n\<le>tail" and tail:
    "comma_literal_path tail (comma_boundary_value middle (p+d))
      (comma_boundary_value target (p+d+delta))"
    using step.IH[OF large phase] by blast
  have joined: "comma_literal_path (head+tail) (comma_boundary_value q p)
      (comma_boundary_value target (p+(d+delta)))"
    using comma_literal_path_append[OF head tail] by (simp add: add.assoc)
  have "Suc n\<le>head+tail" using bound positive by arith
  then show ?case using joined by blast
qed

theorem comma_return_unbounded:
  assumes return: "comma_return_path n q q delta" and progress: "0<n"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "comma_literal_unbounded (comma_boundary_value q p)"
  unfolding comma_literal_unbounded_def
proof (intro allI)
  fix bound
  have repeated: "comma_return_path (bound*n) q q (bound*delta)"
    by (rule comma_return_path_repeat[OF return])
  obtain weight where large: "bound*n\<le>weight" and path:
    "comma_literal_path weight (comma_boundary_value q p)
      (comma_boundary_value q (p+bound*delta))"
    using comma_return_path_literal[OF repeated exponent phase] by blast
  have "bound\<le>bound*n" using progress by (simp add: mult_le_cancel_left1)
  then show "\<exists>weight\<ge>bound. \<exists>target.
      comma_literal_path weight (comma_boundary_value q p) target"
    using large path by (meson order_trans)
qed

corollary comma_nine_return_infinite:
  assumes "comma_return_path 314 (Comma_N,2,10) (Comma_N,2,10) 924"
  shows "\<exists>path :: nat \<Rightarrow> nat. path 0=19999999999 \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
proof -
  have "comma_literal_unbounded (comma_boundary_value (Comma_N,2,10) 10)"
    by (rule comma_return_unbounded[OF assms]) simp_all
  then show ?thesis using comma_literal_unbounded_infinite_path
    by (simp add: comma_boundary_value_def comma_near_boundary_def)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_return_path_append comma_return_path_repeat comma_return_path_literal
      comma_return_unbounded comma_nine_return_infinite})
    then () else error "Comma semantic return path depends on an oracle";
\<close>

end
