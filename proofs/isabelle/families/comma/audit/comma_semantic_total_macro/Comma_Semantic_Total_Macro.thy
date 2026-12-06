theory Comma_Semantic_Total_Macro
  imports Comma_Decade_Residual_Core.Comma_Decade_Residual_Core
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

declare comma_round_close.simps [simp del]
declare comma_weighted_step_def [simp del]

text \<open>The semantic boundary relation owns the result and physical elapsed
weight. Successful-domain assumptions remain explicit.\<close>

definition comma_semantic_macro_defined :: "comma_boundary_state \<Rightarrow> bool" where
  "comma_semantic_macro_defined q = (\<exists>outcome. comma_boundary_summary_semantics q outcome)"

definition comma_semantic_weighted_macro_defined :: "nat \<Rightarrow> comma_boundary_state \<Rightarrow> bool" where
  "comma_semantic_weighted_macro_defined p q =
    (\<exists>outcome elapsed terminal. comma_semantic_weighted_macro p q outcome elapsed terminal)"

definition comma_semantic_total_macro :: "comma_boundary_state \<Rightarrow> comma_finite_outcome" where
  "comma_semantic_total_macro q = (THE outcome. comma_boundary_summary_semantics q outcome)"

definition comma_semantic_total_weighted_macro ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_finite_outcome \<times> nat \<times> comma_finite_position" where
  "comma_semantic_total_weighted_macro p q =
    (THE result. case result of (outcome,elapsed,terminal) \<Rightarrow>
      comma_semantic_weighted_macro p q outcome elapsed terminal)"

lemma comma_semantic_total_macro_agrees:
  assumes semantics: "comma_boundary_summary_semantics q outcome"
  shows "comma_semantic_total_macro q=outcome"
  unfolding comma_semantic_total_macro_def
  by (rule the_equality) (use semantics comma_semantic_macro_unique in blast)+

lemma comma_semantic_total_macro_correct:
  assumes "comma_semantic_macro_defined q"
  shows "comma_boundary_summary_semantics q (comma_semantic_total_macro q)"
proof -
  obtain outcome where semantics: "comma_boundary_summary_semantics q outcome"
    using assms by (auto simp: comma_semantic_macro_defined_def)
  then show ?thesis using comma_semantic_total_macro_agrees[OF semantics] by simp
qed

lemma comma_semantic_total_weighted_macro_agrees:
  assumes semantics: "comma_semantic_weighted_macro p q outcome elapsed terminal"
  shows "comma_semantic_total_weighted_macro p q=(outcome,elapsed,terminal)"
  unfolding comma_semantic_total_weighted_macro_def
  by (rule the_equality) (use semantics comma_semantic_weighted_macro_unique
      in \<open>auto split: prod.splits\<close>)+

lemma comma_semantic_total_weighted_macro_correct:
  assumes "comma_semantic_weighted_macro_defined p q"
  obtains outcome elapsed terminal where
    "comma_semantic_total_weighted_macro p q=(outcome,elapsed,terminal)"
    "comma_semantic_weighted_macro p q outcome elapsed terminal"
proof -
  obtain outcome elapsed terminal where semantics:
    "comma_semantic_weighted_macro p q outcome elapsed terminal"
    using assms by (auto simp: comma_semantic_weighted_macro_defined_def)
  show thesis by (rule that[OF comma_semantic_total_weighted_macro_agrees[OF semantics] semantics])
qed

lemma comma_semantic_macro_defined_weighted:
  assumes defined: "comma_semantic_macro_defined q"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "comma_semantic_weighted_macro_defined p q"
proof -
  obtain outcome where semantics: "comma_boundary_summary_semantics q outcome"
    using defined by (auto simp: comma_semantic_macro_defined_def)
  obtain elapsed terminal where
    "comma_semantic_weighted_macro p q outcome elapsed terminal"
    using comma_semantic_macro_has_weight[OF semantics exponent phase] by blast
  then show ?thesis by (auto simp: comma_semantic_weighted_macro_defined_def)
qed

lemma comma_semantic_total_weighted_macro_erasure:
  assumes defined: "comma_semantic_macro_defined q"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "fst (comma_semantic_total_weighted_macro p q)=comma_semantic_total_macro q"
proof -
  obtain outcome elapsed terminal where result:
    "comma_semantic_total_weighted_macro p q=(outcome,elapsed,terminal)"
    and semantics: "comma_semantic_weighted_macro p q outcome elapsed terminal"
    using comma_semantic_total_weighted_macro_correct
      [OF comma_semantic_macro_defined_weighted[OF assms]] by blast
  have "comma_boundary_summary_semantics q outcome"
    by (rule comma_semantic_weighted_macro_outcome[OF semantics])
  then show ?thesis using result comma_semantic_total_macro_agrees by simp
qed

definition comma_semantic_total_children :: "comma_boundary_state \<Rightarrow> comma_boundary_state list" where
  "comma_semantic_total_children q =
    (case comma_semantic_total_macro q of
       Comma_Landmine_At d \<Rightarrow> []
     | Comma_Fork_At a d \<Rightarrow>
       [(Comma_N,a,(snd (snd q)+d) mod 924),
        (Comma_Z,a,(snd (snd q)+d) mod 924)])"


lemma comma_semantic_total_children_valid:
  assumes defined: "comma_semantic_macro_defined q"
    and valid: "comma_boundary_valid q"
  shows "set (comma_semantic_total_children q) \<subseteq> {r. comma_boundary_valid r}"
proof -
  let ?p = "comma_boundary_sample_exponent q"
  have exponent: "5\<le>?p" by (rule comma_boundary_sample_admitted(1)[OF valid])
  have phase: "?p mod 924 = snd (snd q)"
    using comma_boundary_sample_admitted(2)[OF valid] by (cases q; auto split: prod.splits)
  obtain outcome weight terminal where weighted:
      "comma_semantic_weighted_macro ?p q outcome weight terminal"
    and result: "comma_semantic_total_weighted_macro ?p q=(outcome,weight,terminal)"
    using comma_semantic_total_weighted_macro_correct
      [OF comma_semantic_macro_defined_weighted[OF defined exponent phase]] by blast
  have outcome: "outcome=comma_semantic_total_macro q"
    using comma_semantic_total_weighted_macro_erasure[OF defined exponent phase] result by simp
  show ?thesis
  proof (cases "comma_semantic_total_macro q")
    case (Comma_Landmine_At d)
    then show ?thesis by (simp add: comma_semantic_total_children_def)
  next
    case (Comma_Fork_At a d)
    have trace: "comma_semantic_weighted_round ?p (snd (snd q)) (comma_finite_initial q)
        (Comma_Fork_At a d) weight terminal"
      using weighted outcome Comma_Fork_At by (simp add: comma_semantic_weighted_macro_def)
    have finite: "comma_finite_step (snd (snd q) mod 924) terminal = Comma_Fork a d"
      using comma_semantic_weighted_round_terminal[OF trace] by simp
    have bounds: "2\<le>a \<and> a\<le>9" by (rule comma_finite_fork_digit_bounds[OF finite])
    show ?thesis using bounds Comma_Fork_At
      by (auto simp: comma_semantic_total_children_def comma_boundary_valid_def)
  qed
qed

lemma comma_semantic_boundary_macro_exists:
  assumes total: "\<And>s. comma_decade_admitted s \<Longrightarrow>
      \<exists>rounds. comma_decade_finishes s rounds"
    and valid: "comma_boundary_valid q"
  shows "comma_semantic_macro_defined q"
proof -
  obtain kind a r where q: "q=(kind,a,r)" by (cases q) auto
  let ?source = "comma_finite_initial q"
  have admitted: "comma_round_admitted ?source"
    and delta: "comma_round_delta ?source=0"
    using valid by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)+
  obtain n t event where close: "comma_round_close r ?source=(n,t,event)"
    by (cases "comma_round_close r ?source") auto
  have event_valid: "event\<noteq>Comma_Round_Invalid"
    by (rule comma_round_close_admitted(2)[OF close admitted])
  show ?thesis
  proof (cases event)
    case (Comma_Round_Fork b d)
    then show ?thesis using valid close
      by (auto simp: comma_semantic_macro_defined_def comma_boundary_summary_semantics_def q)
  next
    case (Comma_Round_Landmine d)
    then show ?thesis using valid close
      by (auto simp: comma_semantic_macro_defined_def comma_boundary_summary_semantics_def q)
  next
    case (Comma_Round_Cross target)
    obtain x where x: "x\<le>90" "target=Comma_Entry 1 1 x"
      using comma_round_close_crossing_phase[of r ?source n t target]
        close Comma_Round_Cross admitted delta by auto
    let ?state = "Comma_Decade ((r+1) mod 924) x"
    have state: "comma_decade_admitted ?state" using x by simp
    obtain rounds where finishes: "comma_decade_finishes ?state rounds"
      using total[OF state] by blast
    obtain h terminal where summary: "comma_decade_exact_summary ?state h terminal"
      using comma_decade_finishes_exact_summary[OF finishes state] by blast
    show ?thesis using valid close Comma_Round_Cross x state summary
      by (auto simp: comma_semantic_macro_defined_def comma_boundary_summary_semantics_def q Let_def)
  next
    case Comma_Round_Invalid
    then show ?thesis using event_valid by contradiction
  qed
qed

corollary comma_semantic_boundary_macro_exists_from_residual_classifier:
  assumes classifier: "comma_decade_residual_classifier_ok C"
    and valid: "comma_boundary_valid q"
  shows "comma_semantic_macro_defined q"
proof (rule comma_semantic_boundary_macro_exists[OF _ valid])
  fix s assume admitted: "comma_decade_admitted s"
  have summary: "comma_decade_exact_summary s (fst (C s)) (snd (C s))"
    by (rule comma_residual_classifier_sound[OF classifier admitted]) simp
  have "comma_decade_finishes s (Suc (fst (C s)))"
    by (rule comma_decade_exact_summary_finishes[OF summary])
  then show "\<exists>rounds. comma_decade_finishes s rounds" by blast
qed

text \<open>The total functions above are semantic descriptions. Their
correctness theorems require a successful domain; HOL's definite description
outside that domain is not admission evidence and is not an executable code
equation. No concrete all-boundary totality theorem is asserted here.\<close>

ML \<open>
  val semantic_macro_authority =
    @{thms comma_semantic_total_macro_agrees comma_semantic_total_weighted_macro_agrees
      comma_semantic_total_macro_correct comma_semantic_total_weighted_macro_correct
      comma_semantic_macro_defined_weighted comma_semantic_total_weighted_macro_erasure
      comma_semantic_total_children_valid
      comma_semantic_boundary_macro_exists comma_semantic_boundary_macro_exists_from_residual_classifier};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Semantic boundary macro"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) semantic_macro_authority;
  val _ = Comma_Proof_Dependency_Audit.require_expected_paths @{context} "Semantic boundary macro"
    ["comma_semantic_macro_has_weight"] semantic_macro_authority;
\<close>
end
