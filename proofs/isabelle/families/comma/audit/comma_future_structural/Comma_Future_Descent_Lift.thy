theory Comma_Future_Descent_Lift
  imports Comma_Future_Structural_Check
    Comma_Ordered_Future_Literal.Comma_Ordered_Future_Literal
begin

text \<open>
Generic bridges for the weaker structural future certificate.  The certificate
requires closure, strict rank decrease on every child of a ranked state, and a
unique unranked child.  These lemmas intentionally do not recover the legacy
exact-rank predecessor law or make any claim about a concrete cycle or source
root.
\<close>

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

lemma comma_structural_survivor_literal_prefix:
  assumes checked: "comma_future_structural_witness rank"
    and valid: "comma_boundary_valid q" and live: "rank q=None"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<exists>weight\<ge>n. \<exists>target.
    comma_literal_path weight (comma_boundary_value q p) target"
  by (rule comma_semantic_survivor_literal_prefix
    [OF comma_future_certificate_survivor_conditions[OF comma_legacy_future_certificate[OF checked]]
      valid live exponent phase])

theorem comma_structural_loser_no_infinite_literal_path:
  assumes checked: "comma_future_structural_witness rank"
    and valid: "comma_boundary_valid q" and ranked: "rank q=Some n"
    and exponent: "5\<le>p" and phase: "p mod 924=snd (snd q)"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
  using comma_future_certificate_literal_path_iff
    [OF comma_legacy_future_certificate[OF checked] valid exponent phase] ranked by simp

theorem comma_structural_survivor_infinite_literal_path:
  assumes "comma_future_structural_witness rank"
    "comma_boundary_valid q" "rank q=None"
    "5\<le>p" "p mod 924=snd (snd q)"
  shows "\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value q p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
  using comma_future_certificate_literal_path_iff
    [OF comma_legacy_future_certificate[OF assms(1)] assms(2,4,5)] assms(3) by simp

text \<open>
The existing weighted literal bridge needs only child closure from the
certificate.  This corollary keeps that transport available without importing
the exact-rank witness.  The cycle itself remains an explicit premise.
\<close>

theorem comma_structural_descent_cycle_literal_returns:
  assumes cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    and cycle: "comma_semantic_surviving_delta_path (\<lambda>r. rank r=None) 314 q q 924"
    and valid: "comma_boundary_valid q"
    and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>weight\<ge>k*314. comma_literal_path weight
    (comma_boundary_value q p) (comma_boundary_value q (p+k*924))"
  by (rule comma_semantic_surviving_cycle_literal_returns[OF cycle valid exponent phase])

theorem comma_structural_descent_cycle_unbounded:
  assumes cert: "comma_descent_witness comma_semantic_total_children
      (set comma_boundary_states) rank"
    and cycle: "comma_semantic_surviving_delta_path (\<lambda>r. rank r=None) 314 q q 924"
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
    and cycle: "comma_semantic_surviving_delta_path (\<lambda>r. rank r=None) 314 q q 924"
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
      comma_future_certificate_literal_path_iff
      comma_semantic_survivor_literal_prefix
      comma_semantic_survivor_infinite_literal_path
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
      comma_future_certificate_literal_path_iff
      comma_semantic_survivor_literal_prefix
      comma_semantic_survivor_infinite_literal_path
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
