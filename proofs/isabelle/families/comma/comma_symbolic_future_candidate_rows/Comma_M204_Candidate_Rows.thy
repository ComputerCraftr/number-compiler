theory Comma_M204_Candidate_Rows
  imports Comma_Symbolic_Future_Candidate.Comma_M204_Rankfree_Candidate
    Comma_Symbolic_Future_Word_Elimination.Comma_Future_Word_Elimination
begin

fun comma_future_graph_row_ok :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "comma_future_graph_row_ok dead vertex_bound q [] = dead q"
| "comma_future_graph_row_ok dead vertex_bound q [left,right] =
    (left < vertex_bound \<and> right < vertex_bound \<and>
      (if dead q then dead left \<and> dead right else dead left \<noteq> dead right))"
| "comma_future_graph_row_ok _ _ _ _ = False"

definition comma_m204_graph_row_ok :: "nat \<Rightarrow> bool" where
  "comma_m204_graph_row_ok q =
    (comma_future_graph_row_ok (comma_future_word_member comma_m204_dead_words)
      4716 q (comma_m204_graph_children q) \<and>
      (\<not> comma_future_word_member comma_m204_dead_words q \<longrightarrow>
        q \<in> set comma_m204_graph_live))"

ML_file "check_rows.ML"

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Candidate_Rows"
    "future" NONE NONE "row-closure" Comma_M204_Candidate_Rows.publish lthy
\<close>

lemma comma_m204_graph_bounded_live_exact:
  assumes "q < 4716"
  shows "(q \<in> set comma_m204_graph_live) = (\<not> comma_future_word_member comma_m204_dead_words q)"
  using assms comma_m204_checked_candidate_rows comma_m204_checked_live_list
  by (auto simp: list_all_iff comma_m204_graph_row_ok_def)

lemma comma_m204_dead_word_vertices_exact:
  "comma_future_word_vertices comma_m204_dead_words = {0..<4716} - set comma_m204_graph_live"
proof (rule set_eqI)
  fix q :: nat
  have bound: "q < 4716" if dead: "comma_future_word_member comma_m204_dead_words q"
  proof (rule ccontr)
    assume outside: "\<not> q < 4716"
    have quot: "q div 64 < 74" and bit: "bit (comma_m204_dead_words ! (q div 64)) (q mod 64)"
      using dead comma_m204_dead_words_extent(1) unfolding comma_future_word_member_def by auto
    have rem: "q mod 64 < 64" by simp
    have split: "q div 64 * 64 + q mod 64 = q" by (rule div_mult_mod_eq)
    have final: "q div 64 = 73" and offset: "44 \<le> q mod 64"
      using outside quot rem split by arith+
    have word: "comma_m204_dead_words ! 73 < (2::nat)^44"
      using comma_m204_dead_words_extent(2)
      by (simp add: power_numeral_even power_numeral_odd Let_def)
    have "(2::nat)^44 \<le> 2^(q mod 64)"
      using offset by (intro power_increasing) simp_all
    with word have zero: "(comma_m204_dead_words ! 73) div 2^(q mod 64) = 0"
      by (intro div_less) simp
    show False using bit final zero by (simp add: bit_iff_odd_drop_bit drop_bit_eq_div)
  qed
  show "q \<in> comma_future_word_vertices comma_m204_dead_words \<longleftrightarrow>
      q \<in> {0..<4716} - set comma_m204_graph_live"
    using bound comma_m204_graph_bounded_live_exact[of q]
    by (auto simp: comma_future_word_vertices_def)
qed

definition comma_m204_graph_slots :: "nat \<Rightarrow> nat option \<times> nat option" where
  "comma_m204_graph_slots q =
    (case comma_m204_graph_children q of [left,right] \<Rightarrow> (Some left, Some right)
     | _ \<Rightarrow> (None, None))"

lemma comma_future_graph_row_ok_cases:
  assumes "comma_future_graph_row_ok dead vertex_bound q row"
  obtains (terminal) "row = []" "dead q"
    | (fork) left right where "row = [left,right]" "left < vertex_bound" "right < vertex_bound"
      "if dead q then dead left \<and> dead right else dead left \<noteq> dead right"
proof (cases row)
  case Nil
  then show thesis using assms terminal by simp
next
  case (Cons left rest)
  note row = Cons
  show thesis
  proof (cases rest)
    case Nil
    then show thesis using assms row by simp
  next
    case (Cons right tail)
    note rest = Cons
    show thesis
    proof (cases tail)
      case Nil
      then show thesis using assms row rest by (auto intro: fork)
    next
      case Cons
      then show thesis using assms row rest by simp
    qed
  qed
qed

lemma comma_m204_graph_ordered_row_obligations:
  assumes q: "q < 4716"
  shows
    edge_closed: "\<And>slot r. comma_future_edge comma_m204_graph_slots q slot = Some r \<Longrightarrow> r < 4716"
  and dead_closed: "\<And>slot r. q \<notin> set comma_m204_graph_live \<Longrightarrow>
    comma_future_edge comma_m204_graph_slots q slot = Some r \<Longrightarrow> r \<notin> set comma_m204_graph_live"
  and unique_live: "q \<in> set comma_m204_graph_live \<Longrightarrow>
    \<exists>!slot. slot < 2 \<and>
      (\<exists>r\<in>set comma_m204_graph_live. comma_future_edge comma_m204_graph_slots q slot = Some r)"
proof -
  let ?dead = "comma_future_word_member comma_m204_dead_words"
  let ?live = "set comma_m204_graph_live"
  have checked: "comma_future_graph_row_ok ?dead 4716 q (comma_m204_graph_children q)"
    using q comma_m204_checked_candidate_rows
    by (auto simp: list_all_iff comma_m204_graph_row_ok_def)
  have member: "r \<in> ?live \<longleftrightarrow> \<not> ?dead r" if "r < 4716" for r
    by (rule comma_m204_graph_bounded_live_exact[OF that])
  have edges: "comma_future_edge comma_m204_graph_slots q slot = Some r \<Longrightarrow>
      r < 4716 \<and> (q \<notin> ?live \<longrightarrow> r \<notin> ?live)" for slot r
    using checked
    by (cases rule: comma_future_graph_row_ok_cases)
      (auto simp: comma_future_edge_def comma_m204_graph_slots_def member[OF q]
        member split: if_splits)
  show "\<And>slot r. comma_future_edge comma_m204_graph_slots q slot = Some r \<Longrightarrow> r < 4716"
    using edges by blast
  show "\<And>slot r. q \<notin> ?live \<Longrightarrow>
      comma_future_edge comma_m204_graph_slots q slot = Some r \<Longrightarrow> r \<notin> ?live"
    using edges by blast
  assume live: "q \<in> ?live"
  then have qlive: "\<not> ?dead q" by (simp add: member[OF q])
  show "\<exists>!slot. slot < 2 \<and>
      (\<exists>r\<in>?live. comma_future_edge comma_m204_graph_slots q slot = Some r)"
    using checked
  proof (cases rule: comma_future_graph_row_ok_cases)
    case terminal
    then show ?thesis using qlive by simp
  next
    case (fork left right)
    have alternatives: "(left \<in> ?live) \<noteq> (right \<in> ?live)"
      using fork qlive by (simp add: member)
    have edge: "(\<exists>r\<in>?live. comma_future_edge comma_m204_graph_slots q slot = Some r)
        \<longleftrightarrow> (slot = 0 \<and> left \<in> ?live) \<or> (slot = 1 \<and> right \<in> ?live)" for slot
      by (auto simp: comma_future_edge_def comma_m204_graph_slots_def fork split: if_splits)
    show ?thesis
    proof (cases "left \<in> ?live")
      case True
      then show ?thesis using alternatives by (intro ex1I[of _ 0]) (auto simp: edge)
    next
      case False
      then show ?thesis using alternatives by (intro ex1I[of _ 1]) (auto simp: edge)
    qed
  qed
qed

lemma comma_m204_graph_slots_exact:
  assumes "q < 4716"
  shows "r \<in> set (comma_m204_graph_children q) \<longleftrightarrow>
    (\<exists>slot<2. comma_future_edge comma_m204_graph_slots q slot = Some r)"
proof -
  have checked: "comma_future_graph_row_ok (comma_future_word_member comma_m204_dead_words)
      4716 q (comma_m204_graph_children q)"
    using assms comma_m204_checked_candidate_rows
    by (auto simp: list_all_iff comma_m204_graph_row_ok_def)
  show ?thesis
    using checked
  proof (cases rule: comma_future_graph_row_ok_cases)
    case terminal
    then show ?thesis by (simp add: comma_m204_graph_slots_def comma_future_edge_def)
  next
    case (fork left right)
    have slots: "comma_future_edge comma_m204_graph_slots q slot = Some r \<longleftrightarrow>
        (slot = 0 \<and> r = left) \<or> (slot = 1 \<and> r = right)" for slot
      by (auto simp: comma_m204_graph_slots_def comma_future_edge_def fork split: if_splits)
    show ?thesis
    proof
      assume "r \<in> set (comma_m204_graph_children q)"
      then have "r = left \<or> r = right" using fork by simp
      then show "\<exists>slot<2. comma_future_edge comma_m204_graph_slots q slot = Some r"
      proof
        assume "r = left"
        then show ?thesis using fork
          by (rule_tac x=0 in exI) (simp add: comma_m204_graph_slots_def comma_future_edge_def)
      next
        assume "r = right"
        then show ?thesis using fork
          by (rule_tac x=1 in exI) (simp add: comma_m204_graph_slots_def comma_future_edge_def)
      qed
    next
      assume "\<exists>slot<2. comma_future_edge comma_m204_graph_slots q slot = Some r"
      then show "r \<in> set (comma_m204_graph_children q)" using fork by (auto simp: slots)
    qed
  qed
qed

lemma comma_m204_graph_word_edges_exact:
  "comma_future_list_edges comma_m204_graph_children (comma_future_word_vertices comma_m204_dead_words) =
    comma_future_dead_edges {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
  by (auto simp: comma_future_list_edges_def comma_future_dead_edges_def
    comma_m204_dead_word_vertices_exact comma_m204_graph_slots_exact
    dest: comma_m204_graph_ordered_row_obligations(2))

theorem comma_m204_graph_from_elimination:
  assumes "comma_future_eliminates
    (comma_future_list_edges comma_m204_graph_children (comma_future_word_vertices comma_m204_dead_words))
    (comma_future_word_vertices comma_m204_dead_words) order"
  shows "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
proof -
  let ?vertices = "comma_future_word_vertices comma_m204_dead_words"
  let ?edges = "comma_future_list_edges comma_m204_graph_children ?vertices"
  have bounds: "?edges \<subseteq> ?vertices \<times> ?vertices"
    by (auto simp: comma_future_list_edges_def)
  have "acyclic ?edges"
    by (rule comma_future_elimination_acyclic[OF assms bounds])
  hence acyclic: "acyclic (comma_future_dead_edges {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots)"
    by (simp only: comma_m204_graph_word_edges_exact)
  let ?states = "{0..<(4716::nat)}"
  let ?live = "set comma_m204_graph_live"
  have finite: "finite ?states" by simp
  have live_admitted: "?live \<subseteq> ?states"
    using comma_m204_checked_live_list by (auto simp: list_all_iff)
  have edge_closed: "r \<in> ?states" if "q \<in> ?states"
      "comma_future_edge comma_m204_graph_slots q slot = Some r" for q slot r
  proof -
    have bound: "q < 4716" using that(1) by simp
    have "r < 4716" by (rule comma_m204_graph_ordered_row_obligations(1)[OF bound that(2)])
    then show ?thesis by simp
  qed
  have dead_closed: "r \<notin> ?live" if "q \<in> ?states" "q \<notin> ?live"
      "comma_future_edge comma_m204_graph_slots q slot = Some r" for q slot r
  proof -
    have bound: "q < 4716" using that(1) by simp
    show ?thesis by (rule comma_m204_graph_ordered_row_obligations(2)[OF bound that(2,3)])
  qed
  have live_slot: "\<exists>!slot. slot < 2 \<and>
      (\<exists>r\<in>?live. comma_future_edge comma_m204_graph_slots q slot = Some r)"
    if "q \<in> ?live" for q
  proof -
    have bound: "q < 4716" using live_admitted that by auto
    show ?thesis by (rule comma_m204_graph_ordered_row_obligations(3)[OF bound that])
  qed
  show ?thesis
    by (rule comma_symbolic_future_graph.intro[OF finite live_admitted edge_closed
      dead_closed live_slot acyclic])
qed

ML \<open>
  val checked = @{thms comma_m204_checked_candidate_rows comma_m204_checked_live_list
    comma_m204_graph_bounded_live_exact comma_m204_graph_ordered_row_obligations
    comma_m204_dead_word_vertices_exact comma_m204_graph_slots_exact
    comma_m204_graph_word_edges_exact comma_m204_graph_from_elimination};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 bounded graph rows" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "M204 graph rows exclude retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
