theory Comma_Ordered_Future_Literal
  imports Comma_Ordered_Future.Comma_Ordered_Future
    Comma_Semantic_Literal_Bridge.Comma_Semantic_Literal_Bridge
begin

inductive comma_semantic_surviving_delta_path ::
  "(comma_boundary_state \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    comma_boundary_state \<Rightarrow> comma_boundary_state \<Rightarrow> nat \<Rightarrow> bool"
  for survivor where
  empty: "comma_semantic_surviving_delta_path survivor 0 q q 0"
| step: "comma_semantic_macro_defined q \<Longrightarrow>
    comma_semantic_total_macro q = Comma_Fork_At a d \<Longrightarrow>
    target \<in> set (comma_semantic_total_children q) \<Longrightarrow> survivor target \<Longrightarrow>
    comma_semantic_surviving_delta_path survivor steps target final_state rest \<Longrightarrow>
    comma_semantic_surviving_delta_path survivor (Suc steps) q final_state (d+rest)"

lemma comma_semantic_surviving_delta_path_append:
  assumes first: "comma_semantic_surviving_delta_path survivor n q middle a"
    and second: "comma_semantic_surviving_delta_path survivor m middle final_state b"
  shows "comma_semantic_surviving_delta_path survivor (n+m) q final_state (a+b)"
  using first second
  by (induction rule: comma_semantic_surviving_delta_path.induct)
    (auto intro: comma_semantic_surviving_delta_path.intros simp: add.assoc)

corollary comma_semantic_surviving_cycle_repeats:
  assumes cycle: "comma_semantic_surviving_delta_path survivor 314 q q 924"
  shows "comma_semantic_surviving_delta_path survivor (k*314) q q (k*924)"
proof (induction k)
  case 0
  then show ?case by (simp add: comma_semantic_surviving_delta_path.empty)
next
  case (Suc k)
  have "comma_semantic_surviving_delta_path survivor (k*314+314) q q (k*924+924)"
    by (rule comma_semantic_surviving_delta_path_append[OF Suc.IH cycle])
  then show ?case by (simp add: algebra_simps)
qed

theorem comma_semantic_surviving_delta_path_literal:
  assumes path: "comma_semantic_surviving_delta_path survivor steps q final_state delta"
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
    using comma_semantic_total_children_valid[OF step.hyps(1) step.prems(1)]
      step.hyps(3) by blast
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


lemma comma_semantic_surviving_cycle_literal_returns:
  assumes cycle: "comma_semantic_surviving_delta_path survivor 314 q q 924"
    and valid: "comma_boundary_valid q" and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>weight\<ge>k*314. comma_literal_path weight
    (comma_boundary_value q p) (comma_boundary_value q (p+k*924))"
  by (rule comma_semantic_surviving_delta_path_literal
    [OF comma_semantic_surviving_cycle_repeats[OF cycle] valid exponent phase])


text \<open>A terminating semantic child tree excludes an infinite physical
path, independently of how the terminating tree was certified.  The prefix to
the next ordered fork retains its physical weight and exponent transport.\<close>

theorem comma_semantic_terminating_no_infinite_literal_path:
  assumes defined_all: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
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
    have valid: "comma_boundary_valid target"
      using comma_semantic_total_children_valid[OF defined_all[OF branch.prems(1)] branch.prems(1)]
        child by blast
    have "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value target p' \<and>
        (\<forall>j. comma_child (path j) (path (Suc j))))"
      by (rule branch.IH[OF child valid exponent phase])
    then show False using infinite by contradiction
  qed
qed

text \<open>Infinitude needs a closed surviving set, not a census of its
cycle. Induction extends any admitted survivor by one complete macro with
strictly positive literal weight. Actual exponents are transported on each
edge; no equality of absolute endpoints or weights is assumed.\<close>

lemma comma_semantic_survivor_literal_prefix:
  assumes defined_all: "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      comma_semantic_macro_defined q"
    and next_live: "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      \<exists>child. child\<in>set (comma_semantic_total_children q) \<and>
        live child"
    and valid: "comma_boundary_valid q" and initial_live: "live q"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<exists>weight\<ge>n. \<exists>target.
    comma_literal_path weight (comma_boundary_value q p) target"
  using valid initial_live exponent phase
proof (induction n arbitrary: q p)
  case 0
  show ?case by (auto intro: comma_literal_path.zero)
next
  case (Suc n)
  obtain child where edge: "child\<in>set (comma_semantic_total_children q)"
    and child_live: "live child"
    using next_live[OF Suc.prems(1,2)] by blast
  have defined: "comma_semantic_macro_defined q"
    by (rule defined_all[OF Suc.prems(1,2)])
  have child_valid: "comma_boundary_valid child"
    using comma_semantic_total_children_valid[OF defined Suc.prems(1)] edge by blast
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

lemma comma_future_certificate_survivor_conditions:
  assumes checked: "comma_boundary_future_certificate live"
  shows "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      comma_semantic_macro_defined q"
    and "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      \<exists>child. child\<in>set (comma_semantic_total_children q) \<and>
        live child"
  using comma_future_certificate_defined[OF checked]
    comma_future_certificate_choice[OF checked] by blast+

theorem comma_semantic_survivor_infinite_literal_path:
  assumes defined_all: "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      comma_semantic_macro_defined q"
    and next_live: "\<And>q. comma_boundary_valid q \<Longrightarrow> live q \<Longrightarrow>
      \<exists>child. child\<in>set (comma_semantic_total_children q) \<and>
        live child"
    and valid: "comma_boundary_valid q" and initial_live: "live q"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
proof -
  have "comma_literal_unbounded (comma_boundary_value q p)"
    unfolding comma_literal_unbounded_def
    using comma_semantic_survivor_literal_prefix
      [OF defined_all next_live valid initial_live exponent phase] by blast
  then show ?thesis by (rule comma_literal_unbounded_infinite_path)
qed

theorem comma_future_certificate_literal_path_iff:
  assumes cert: "comma_boundary_future_certificate live"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "live q \<longleftrightarrow> (\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
proof (cases "live q")
  case True
  then show ?thesis using comma_semantic_survivor_infinite_literal_path
    [OF comma_future_certificate_survivor_conditions[OF cert] valid True exponent phase] by blast
next
  case False
  have dead: "comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_future_certificate_terminates[OF cert valid False])
  show ?thesis using comma_semantic_terminating_no_infinite_literal_path
    [OF comma_future_certificate_defined[OF cert] dead valid exponent phase] False by blast
qed

ML \<open>
  val facts = @{thms comma_semantic_surviving_delta_path_append
    comma_semantic_surviving_delta_path_literal comma_semantic_surviving_cycle_literal_returns
    comma_semantic_terminating_no_infinite_literal_path
    comma_semantic_survivor_literal_prefix comma_semantic_survivor_infinite_literal_path
    comma_future_certificate_literal_path_iff};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered future literal laws" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Ordered future literal laws depend on an oracle or skipped proof";
\<close>

end
