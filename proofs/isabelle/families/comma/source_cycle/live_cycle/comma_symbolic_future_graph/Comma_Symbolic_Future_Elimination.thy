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

text \<open>This executable form can be fed an untrusted deletion proposal.
It is independent of the representation used to produce that proposal.\<close>

fun comma_future_check_elimination ::
  "('a \<Rightarrow> 'a list) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "comma_future_check_elimination children remaining [] = (remaining = [])"
| "comma_future_check_elimination children remaining (q # rest) =
    (q \<in> set remaining \<and>
      list_all (\<lambda>r. r \<notin> set remaining) (children q) \<and>
      comma_future_check_elimination children (removeAll q remaining) rest)"

definition comma_future_list_edges ::
  "('a \<Rightarrow> 'a list) \<Rightarrow> 'a set \<Rightarrow> ('a \<times> 'a) set" where
  "comma_future_list_edges children vertices =
    {(r,q). q \<in> vertices \<and> r \<in> vertices \<and> r \<in> set (children q)}"

lemma comma_future_check_elimination_sound:
  assumes check: "comma_future_check_elimination children remaining order"
  shows "comma_future_eliminates (comma_future_list_edges children vertices)
    (set remaining) order"
  using check
proof (induction order arbitrary: remaining)
  case Nil
  then show ?case by simp
next
  case (Cons a order)
  have tail: "comma_future_eliminates (comma_future_list_edges children vertices)
      (set remaining - {a}) order"
    using Cons.IH[of "removeAll a remaining"] Cons.prems
    by (simp only: comma_future_check_elimination.simps set_removeAll)
  show ?case using Cons.prems tail
    by (auto simp: comma_future_list_edges_def list_all_iff)
qed

theorem comma_future_check_elimination_acyclic:
  assumes "comma_future_check_elimination children remaining order"
  shows "acyclic (comma_future_list_edges children (set remaining))"
  by (rule comma_future_elimination_acyclic
      [OF comma_future_check_elimination_sound[OF assms]])
    (auto simp: comma_future_list_edges_def)

definition comma_future_dead_children ::
  "'a set \<Rightarrow> ('a \<Rightarrow> 'a option \<times> 'a option) \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "comma_future_dead_children dead children q =
    filter (\<lambda>r. r \<in> dead)
      ((case fst (children q) of None \<Rightarrow> [] | Some r \<Rightarrow> [r]) @
       (case snd (children q) of None \<Rightarrow> [] | Some r \<Rightarrow> [r]))"

lemma comma_future_dead_edges_as_list:
  assumes closed: "\<And>q slot r. q \<in> states \<Longrightarrow> q \<notin> live \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r \<notin> live"
  shows "comma_future_dead_edges states live children =
    comma_future_list_edges (comma_future_dead_children (states - live) children) (states - live)"
proof -
  have slots: "(\<exists>slot<2. comma_future_edge children q slot = Some r) \<longleftrightarrow>
      fst (children q) = Some r \<or> snd (children q) = Some r" for q r
  proof
    assume "\<exists>slot<2. comma_future_edge children q slot = Some r"
    then obtain slot where bound: "slot < 2" and edge: "comma_future_edge children q slot = Some r" by blast
    have "slot = 0 \<or> slot = 1" using bound by arith
    then show "fst (children q) = Some r \<or> snd (children q) = Some r"
      using edge by (auto simp: comma_future_edge_def)
  next
    assume "fst (children q) = Some r \<or> snd (children q) = Some r"
    then show "\<exists>slot<2. comma_future_edge children q slot = Some r"
    proof
      assume "fst (children q) = Some r"
      then show ?thesis by (rule_tac x=0 in exI) (simp add: comma_future_edge_def)
    next
      assume "snd (children q) = Some r"
      then show ?thesis by (rule_tac x=1 in exI) (simp add: comma_future_edge_def)
    qed
  qed
  have member: "r \<in> set (comma_future_dead_children (states - live) children q) \<longleftrightarrow>
      r \<in> states - live \<and>
        (fst (children q) = Some r \<or> snd (children q) = Some r)" for q r
    by (cases "fst (children q)"; cases "snd (children q)")
      (auto simp: comma_future_dead_children_def)
  have dead_target: "q \<in> states \<Longrightarrow> q \<notin> live \<Longrightarrow>
      fst (children q) = Some r \<or> snd (children q) = Some r \<Longrightarrow> r \<notin> live" for q r
    using closed[of q 0 r] closed[of q 1 r] by (auto simp: comma_future_edge_def)
  show ?thesis
    by (auto simp: comma_future_dead_edges_def comma_future_list_edges_def slots member
      dest: dead_target)
qed

theorem comma_future_dead_elimination_acyclic:
  assumes vertices: "set remaining = states - live"
    and closed: "\<And>q slot r. q \<in> states \<Longrightarrow> q \<notin> live \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> r \<notin> live"
    and check: "comma_future_check_elimination
      (comma_future_dead_children (states - live) children) remaining order"
  shows "acyclic (comma_future_dead_edges states live children)"
  using comma_future_check_elimination_acyclic[OF check]
    comma_future_dead_edges_as_list[OF closed] vertices by simp

definition comma_future_mask_vertices :: "nat \<Rightarrow> nat set" where
  "comma_future_mask_vertices remaining_bits = {q. bit remaining_bits q}"

fun comma_future_check_mask_elimination ::
  "(nat \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "comma_future_check_mask_elimination children remaining_bits [] = (remaining_bits = 0)"
| "comma_future_check_mask_elimination children remaining_bits (q # rest) =
    (bit remaining_bits q \<and> list_all (\<lambda>r. \<not> bit remaining_bits r) (children q) \<and>
      comma_future_check_mask_elimination children (unset_bit q remaining_bits) rest)"

lemma comma_future_check_mask_elimination_sound:
  assumes "comma_future_check_mask_elimination children remaining_bits order"
  shows "comma_future_eliminates (comma_future_list_edges children vertices)
    (comma_future_mask_vertices remaining_bits) order"
  using assms
proof (induction order arbitrary: remaining_bits)
  case Nil
  then show ?case by (simp add: comma_future_mask_vertices_def)
next
  case (Cons q order)
  have removed: "comma_future_mask_vertices (unset_bit q remaining_bits) =
      comma_future_mask_vertices remaining_bits - {q}"
    by (auto simp: comma_future_mask_vertices_def bit_unset_bit_iff)
  have tail: "comma_future_eliminates (comma_future_list_edges children vertices)
      (comma_future_mask_vertices remaining_bits - {q}) order"
    using Cons.IH[of "unset_bit q remaining_bits"] Cons.prems
    by (simp only: comma_future_check_mask_elimination.simps removed)
  show ?case using Cons.prems tail
    by (auto simp: comma_future_mask_vertices_def comma_future_list_edges_def list_all_iff)
qed

theorem comma_future_check_mask_elimination_acyclic:
  assumes "comma_future_check_mask_elimination children remaining_bits order"
  shows "acyclic (comma_future_list_edges children (comma_future_mask_vertices remaining_bits))"
  by (rule comma_future_elimination_acyclic
      [OF comma_future_check_mask_elimination_sound[OF assms]])
    (auto simp: comma_future_list_edges_def)

ML \<open>
  val checked = @{thms comma_future_elimination_acyclic
    comma_future_check_elimination_acyclic comma_future_dead_elimination_acyclic
    comma_future_check_mask_elimination_acyclic};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Future elimination used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
      error "Future elimination contains skipped proofs" else ();
\<close>

end
